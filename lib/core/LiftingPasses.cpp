#include "LiftingPasses.h"
#include "cobra/core/BitWidth.h"
#include "cobra/core/Classifier.h"
#include "cobra/core/ExprCost.h"
#include "cobra/core/ExprUtils.h"
#include "cobra/core/Profile.h"
#include "cobra/core/SignatureEval.h"

#include <algorithm>
#include <cassert>
#include <functional>
#include <optional>
#include <unordered_map>
#include <unordered_set>

namespace cobra {

    namespace {

        // Binary bitwise ops (`&`, `|`, `^`) are true semilinearity boundaries
        // for arithmetic children; unary `~E` is linear (`-E - 1`) and must not
        // hide an entire arithmetic body from lifting.
        bool IsBitwiseKind(Expr::Kind k) {
            return k == Expr::Kind::kAnd || k == Expr::Kind::kOr || k == Expr::Kind::kXor;
        }

        bool IsArithmeticRoot(Expr::Kind k) {
            return k == Expr::Kind::kAdd || k == Expr::Kind::kMul || k == Expr::Kind::kNeg;
        }

        struct LiftCandidate
        {
            const Expr *subtree;
            size_t hash;
        };

        // Single source of truth for the lift predicate, shared by
        // CollectLiftableAtoms and ReplaceAtomsWithVirtual. Drift between
        // the two sites would silently corrupt the rewrite (collected
        // atoms not replaced, or non-collected nodes replaced with
        // virtual variables).
        //
        // Any comparison-free arithmetic-rooted subtree (`+`, `*`, `-`) directly
        // under a bitwise operator breaks semilinearity — even when it internally
        // holds casts/shifts (e.g. `sext`/`ashr`) — and lifting it exposes outer
        // identities like `~(X | Y) - (X & Y) -> -X - Y - 1`. Subtrees containing
        // comparisons (such as `ssub.sat` / `select`) stay unlifted so outer
        // comparison/free-leaf readings remain intact.
        bool ShouldLift(const Expr &node, bool parent_is_bitwise) {
            return parent_is_bitwise && IsArithmeticRoot(node.kind) && HasVarDep(node)
                && !ContainsComparison(node);
        }

        void CollectLiftableAtoms(
            const Expr &node, bool parent_is_bitwise, std::vector< LiftCandidate > &out
        ) {
            if (ShouldLift(node, parent_is_bitwise)) {
                out.push_back(
                    LiftCandidate{ .subtree = &node, .hash = std::hash< Expr >{}(node) }
                );
                return;
            }

            bool current_is_bitwise = IsBitwiseKind(node.kind);
            for (const auto &child : node.children) {
                CollectLiftableAtoms(*child, current_is_bitwise, out);
            }
        }

        // An atom is identified by its structure: the hash finds the bucket and
        // structural equality decides, so two atoms that only print alike stay
        // apart.
        struct DeduplicatedAtom
        {
            const Expr *subtree;
            size_t hash;
            uint32_t virtual_index;
        };

        std::vector< std::string > AllocateFreshVirtualNames(
            const std::vector< std::string > &existing_vars, const std::string &prefix,
            size_t count
        ) {
            std::unordered_set< std::string > used(existing_vars.begin(), existing_vars.end());
            std::vector< std::string > names;
            names.reserve(count);

            size_t next_suffix = 0;
            while (names.size() < count) {
                auto candidate = prefix + std::to_string(next_suffix++);
                if (!used.insert(candidate).second) { continue; }
                names.push_back(std::move(candidate));
            }

            return names;
        }

        std::vector< DeduplicatedAtom > DeduplicateAtoms(
            const std::vector< LiftCandidate > &candidates, uint32_t first_virtual_index
        ) {
            std::vector< DeduplicatedAtom > result;
            std::unordered_map< size_t, std::vector< size_t > > by_hash;

            for (const auto &cand : candidates) {
                bool found = false;
                auto it    = by_hash.find(cand.hash);
                if (it != by_hash.end()) {
                    for (size_t idx : it->second) {
                        if (ExprStructurallyEqual(*result[idx].subtree, *cand.subtree)) {
                            found = true;
                            break;
                        }
                    }
                }
                if (!found) {
                    auto vi = first_virtual_index + static_cast< uint32_t >(result.size());
                    by_hash[cand.hash].push_back(result.size());
                    result.push_back(
                        DeduplicatedAtom{
                            .subtree       = cand.subtree,
                            .hash          = cand.hash,
                            .virtual_index = vi,
                        }
                    );
                }
            }
            return result;
        }

        std::optional< uint32_t >
        FindVirtualIndex(const Expr &node, const std::vector< DeduplicatedAtom > &atoms) {
            const size_t h = std::hash< Expr >{}(node);
            for (const auto &atom : atoms) {
                if (atom.hash == h && ExprStructurallyEqual(*atom.subtree, node)) {
                    return atom.virtual_index;
                }
            }
            return std::nullopt;
        }

        std::unique_ptr< Expr > ReplaceAtomsWithVirtual(
            const Expr &node, bool parent_is_bitwise,
            const std::vector< DeduplicatedAtom > &atoms
        ) {
            if (ShouldLift(node, parent_is_bitwise)) {
                // CollectLiftableAtoms walks the same predicate before
                // ReplaceAtomsWithVirtual runs, so every node reaching
                // this branch must already be in `atoms`. Assert the
                // invariant rather than producing Variable(UINT32_MAX)
                // on a sentinel miss.
                auto vi = FindVirtualIndex(node, atoms);
                assert(
                    vi.has_value()
                    && "ReplaceAtomsWithVirtual: liftable atom missing from atom table"
                );
                return Expr::Variable(*vi);
            }

            auto result = CloneNode(node);

            bool current_is_bitwise = IsBitwiseKind(node.kind);
            for (const auto &child : node.children) {
                result->children.push_back(
                    ReplaceAtomsWithVirtual(*child, current_is_bitwise, atoms)
                );
            }
            return result;
        }

        void CollectVarSupport(const Expr &e, std::vector< uint32_t > &out) {
            if (e.kind == Expr::Kind::kVariable) {
                for (uint32_t idx : out) {
                    if (idx == e.var_index) { return; }
                }
                out.push_back(e.var_index);
                return;
            }
            for (const auto &c : e.children) { CollectVarSupport(*c, out); }
        }

        // Iterative pre-order walk: this function gates the
        // 50 000-node limit before subsequent recursive helpers run,
        // so it must itself tolerate adversarially deep input ASTs
        // that would blow a recursive call stack.
        uint32_t CountNodes(const Expr &e) {
            uint32_t count = 0;
            std::vector< const Expr * > stack{ &e };
            while (!stack.empty()) {
                const Expr *node = stack.back();
                stack.pop_back();
                ++count;
                for (const auto &c : node->children) { stack.push_back(c.get()); }
            }
            return count;
        }

        static constexpr uint32_t kMinRepeatSize = 4;

        struct RepeatEntry
        {
            size_t hash;
            const Expr *first_occurrence;
            uint32_t count;
            uint32_t size;
            uint32_t first_preorder;
        };

        // Returns `(subtree_size, structural_hash)` via a single bottom-up pass,
        // eliminating both O(n^2) CountNodes and O(n^2) recursive std::hash<Expr>.
        std::pair< uint32_t, size_t > CollectNonLeafSubtrees(
            const Expr &node, uint32_t &preorder_counter,
            std::unordered_map< size_t, std::vector< size_t > > &by_hash,
            std::vector< RepeatEntry > &entries
        ) {
            const uint32_t my_order = preorder_counter++;
            uint32_t subtree_size   = 1;
            size_t h                = std::hash< int >{}(static_cast< int >(node.kind));
            h = detail::hash_combine(h, std::hash< uint64_t >{}(node.constant_val));
            h = detail::hash_combine(h, std::hash< uint32_t >{}(node.var_index));
            for (const auto &child : node.children) {
                const auto [csize, chash] =
                    CollectNonLeafSubtrees(*child, preorder_counter, by_hash, entries);
                subtree_size += csize;
                h = detail::hash_combine(h, chash);
            }

            const bool kIsLeaf =
                (node.kind == Expr::Kind::kConstant || node.kind == Expr::Kind::kVariable);
            if (kIsLeaf) { return { subtree_size, h }; }

            auto hit = by_hash.find(h);
            if (hit != by_hash.end()) {
                for (size_t idx : hit->second) {
                    if (ExprStructurallyEqual(*entries[idx].first_occurrence, node)) {
                        entries[idx].count++;
                        return { subtree_size, h };
                    }
                }
            }

            by_hash[h].push_back(entries.size());
            entries.push_back(
                RepeatEntry{
                    .hash             = h,
                    .first_occurrence = &node,
                    .count            = 1,
                    .size             = subtree_size,
                    .first_preorder   = my_order,
                }
            );
            return { subtree_size, h };
        }

        bool IsAncestorOf(const Expr *ancestor, const Expr *descendant) {
            if (ancestor == descendant) { return true; }
            for (const auto &c : ancestor->children) {
                if (IsAncestorOf(c.get(), descendant)) { return true; }
            }
            return false;
        }

        std::unique_ptr< Expr > ReplaceRepeatsWithVirtual(
            const Expr &node, const std::vector< DeduplicatedAtom > &atoms
        ) {
            // Check if this node matches a replacement target.
            if (node.kind != Expr::Kind::kConstant && node.kind != Expr::Kind::kVariable) {
                size_t h = std::hash< Expr >{}(node);
                for (const auto &atom : atoms) {
                    if (atom.hash == h && ExprStructurallyEqual(*atom.subtree, node)) {
                        return Expr::Variable(atom.virtual_index);
                    }
                }
            }

            auto result = CloneNode(node);

            for (const auto &child : node.children) {
                result->children.push_back(ReplaceRepeatsWithVirtual(*child, atoms));
            }
            return result;
        }

    } // namespace

    Result< PassResult >
    RunLiftArithmeticAtoms(const WorkItem &item, OrchestratorContext &ctx) {
        COBRA_ZONE_N("RunLiftArithmeticAtoms");
        if (!std::holds_alternative< AstPayload >(item.payload)) {
            return Ok(PassResult{ .decision = PassDecision::kNotApplicable });
        }

        const auto &ast               = std::get< AstPayload >(item.payload);
        const auto &vars              = ActiveAstVars(item, ctx);
        const auto &active_eval       = ActiveAstEvaluator(item, ctx);
        const auto original_var_count = static_cast< uint32_t >(vars.size());

        // Collect liftable arithmetic atoms under bitwise parents.
        std::vector< LiftCandidate > candidates;
        bool root_is_bitwise = IsBitwiseKind(ast.expr->kind);
        for (const auto &child : ast.expr->children) {
            CollectLiftableAtoms(*child, root_is_bitwise, candidates);
        }

        if (candidates.empty()) {
            return Ok(PassResult{ .decision = PassDecision::kNotApplicable });
        }

        // Deduplicate by structural hash + structural equality.
        auto atoms = DeduplicateAtoms(candidates, original_var_count);

        // Check max_vars limit (cap lifted outer spaces at 8 variables so
        // 2^outer_vars signature construction never explodes).
        const uint32_t lift_max_vars = std::min< uint32_t >(ctx.opts.max_vars, 8U);
        auto total_vars = original_var_count + static_cast< uint32_t >(atoms.size());
        if (total_vars > lift_max_vars) {
            return Ok(
                PassResult{
                    .decision    = PassDecision::kBlocked,
                    .disposition = ItemDisposition::kRetainCurrent,
                    .reason =
                        ReasonDetail{
                            .top = {
                                .code = {
                                    ReasonCategory::kResourceLimit,
                                    ReasonDomain::kOrchestrator,
                                },
                                .message =
                                    "Lifting would exceed max_vars ("
                                    + std::to_string(total_vars)
                                    + " > "
                                    + std::to_string(ctx.opts.max_vars)
                                    + ")",
                            },
                        },
                }
            );
        }

        // Build outer expression by replacing atoms with virtual vars.
        auto outer_expr = ReplaceAtomsWithVirtual(*ast.expr, false, atoms);

        // When a lifted atom is an invertible unit-coefficient affine form
        // `v = offset ± base` (e.g. `v = 455 - (sp & -16)`), substituting remaining
        // linear-position occurrences of `base` in `outer_expr` with `±(v - offset)`
        // can eliminate original variables from the outer solve (shrinking the
        // lifted truth table without introducing arithmetic under bitwise ops).
        if (atoms.size() == 1) {
            struct UnitAffine
            {
                const Expr *base = nullptr;
                bool neg         = false;
                uint64_t offset  = 0;
            };
            const uint64_t full = Bitmask(ctx.bitwidth);
            auto match_unit_affine = [&](const Expr &e) -> std::optional< UnitAffine > {
                if (e.kind == Expr::Kind::kNeg && e.children.size() == 1
                    && HasVarDep(*e.children[0]))
                {
                    return UnitAffine{ e.children[0].get(), true, 0 };
                }
                if (e.kind == Expr::Kind::kAdd && e.children.size() == 2) {
                    for (size_t s = 0; s < 2; ++s) {
                        if (e.children[s]->kind == Expr::Kind::kConstant) {
                            const uint64_t k = e.children[s]->constant_val & full;
                            const Expr &o    = *e.children[1 - s];
                            if (o.kind == Expr::Kind::kNeg && o.children.size() == 1
                                && HasVarDep(*o.children[0]))
                            {
                                return UnitAffine{ o.children[0].get(), true, k };
                            }
                            if (HasVarDep(o)) {
                                return UnitAffine{ &o, false, k };
                            }
                        }
                    }
                }
                return std::nullopt;
            };
            if (auto aff = match_unit_affine(*atoms[0].subtree)) {
                const uint32_t vi = atoms[0].virtual_index;
                auto make_inv = [&]() -> std::unique_ptr< Expr > {
                    if (aff->neg) {
                        return aff->offset == 0
                            ? Expr::Negate(Expr::Variable(vi))
                            : Expr::Add(
                                  Expr::Constant(aff->offset), Expr::Negate(Expr::Variable(vi))
                              );
                    }
                    const uint64_t neg_off = (0ULL - aff->offset) & full;
                    return neg_off == 0
                        ? Expr::Variable(vi)
                        : Expr::Add(Expr::Variable(vi), Expr::Constant(neg_off));
                };
                bool sub_any = false;
                auto replace_in_linear = [&](auto &self, const Expr &n) -> std::unique_ptr< Expr > {
                    if (ExprStructurallyEqual(n, *aff->base)) {
                        sub_any = true;
                        return make_inv();
                    }
                    if (n.kind == Expr::Kind::kAdd || n.kind == Expr::Kind::kNeg) {
                        auto copy = CloneNode(n);
                        for (const auto &ch : n.children) {
                            copy->children.push_back(self(self, *ch));
                        }
                        return copy;
                    }
                    if (n.kind == Expr::Kind::kMul && n.children.size() == 2
                        && (n.children[0]->kind == Expr::Kind::kConstant
                            || n.children[1]->kind == Expr::Kind::kConstant))
                    {
                        auto copy = CloneNode(n);
                        for (const auto &ch : n.children) {
                            copy->children.push_back(self(self, *ch));
                        }
                        return copy;
                    }
                    return CloneExpr(n);
                };
                auto rewritten = replace_in_linear(replace_in_linear, *outer_expr);
                if (sub_any) {
                    auto count_orig_vars = [&](const Expr &e) -> size_t {
                        std::vector< uint32_t > sup;
                        CollectVarSupport(e, sup);
                        size_t cnt = 0;
                        for (uint32_t idx : sup) {
                            if (idx < original_var_count) { ++cnt; }
                        }
                        return cnt;
                    };
                    if (count_orig_vars(*rewritten) < count_orig_vars(*outer_expr)) {
                        outer_expr = std::move(rewritten);
                    }
                }
            }
        }

        // Build extended variable list: original vars + virtual vars.
        std::vector< std::string > outer_vars = vars;
        auto virtual_names = AllocateFreshVirtualNames(vars, "v", atoms.size());
        outer_vars.insert(
            outer_vars.end(), std::make_move_iterator(virtual_names.begin()),
            std::make_move_iterator(virtual_names.end())
        );

        // Build bindings.
        std::vector< LiftedBinding > bindings;
        bindings.reserve(atoms.size());
        for (const auto &atom : atoms) {
            std::vector< uint32_t > support;
            CollectVarSupport(*atom.subtree, support);

            bindings.push_back(
                LiftedBinding{
                    .kind             = LiftedValueKind::kArithmeticAtom,
                    .outer_var_index  = atom.virtual_index,
                    .subtree          = CloneExpr(*atom.subtree),
                    .structural_hash  = atom.hash,
                    .original_support = std::move(support),
                }
            );
        }

        // Boolean signature for the outer expression.
        auto outer_num_vars = static_cast< uint32_t >(outer_vars.size());
        auto outer_sig = EvaluateBooleanSignature(*outer_expr, outer_num_vars, ctx.bitwidth);

        // Source signature for verification.
        auto source_sig = EvaluateBooleanSignature(*ast.expr, original_var_count, ctx.bitwidth);

        auto baseline_cost = ComputeCost(*ast.expr).cost;

        // Emit the skeleton.
        // Evaluator is std::nullopt — RunBuildSignatureState will
        // recompute from the outer_expr when needed.
        WorkItem skel_item;
        skel_item.payload = LiftedSkeletonPayload{
            .outer_expr = std::move(outer_expr),
            .outer_ctx =
                AstSolveContext{
                                .vars      = std::move(outer_vars),
                                .evaluator = std::nullopt,
                                .input_sig = std::move(outer_sig),
                                },
            .bindings           = std::move(bindings),
            .original_var_count = original_var_count,
            .baseline_cost      = baseline_cost,
            .source_sig         = std::move(source_sig),
            .original_ctx =
                AstSolveContext{
                                .vars      = vars,
                                .evaluator = active_eval,
                                },
        };
        skel_item.features    = item.features;
        skel_item.metadata    = item.metadata;
        skel_item.depth       = item.depth;
        skel_item.rewrite_gen = item.rewrite_gen;
        skel_item.history     = item.history;
        if (item.group_id.has_value()) {
            AcquireHandle(ctx.competition_groups, *item.group_id);
            skel_item.group_id = item.group_id;
        }

        PassResult result;
        result.decision    = PassDecision::kAdvance;
        result.disposition = ItemDisposition::kRetainCurrent;
        result.next.push_back(std::move(skel_item));
        return Ok(std::move(result));
    }

    Result< PassResult >
    RunLiftRepeatedSubexpressions(const WorkItem &item, OrchestratorContext &ctx) {
        COBRA_ZONE_N("RunLiftRepeatedSubexpressions");
        if (!std::holds_alternative< AstPayload >(item.payload)) {
            return Ok(PassResult{ .decision = PassDecision::kNotApplicable });
        }

        const auto &ast               = std::get< AstPayload >(item.payload);
        const auto &vars              = ActiveAstVars(item, ctx);
        const auto &active_eval       = ActiveAstEvaluator(item, ctx);
        const auto original_var_count = static_cast< uint32_t >(vars.size());

        // Guard: skip for very large expression trees to avoid
        // stack overflow in recursive helpers.
        constexpr uint32_t kMaxLiftableNodes = 50'000;
        if (CountNodes(*ast.expr) > kMaxLiftableNodes) {
            return Ok(PassResult{ .decision = PassDecision::kNotApplicable });
        }

        // Candidate discovery: traverse all non-leaf subtrees,
        // group by structural hash + structural equality,
        // track occurrence count, size, and first pre-order index.
        std::unordered_map< size_t, std::vector< size_t > > by_hash;
        std::vector< RepeatEntry > entries;
        uint32_t preorder = 0;
        CollectNonLeafSubtrees(*ast.expr, preorder, by_hash, entries);

        // Filter: keep only candidates with count >= 2 AND size >= 4.
        std::vector< RepeatEntry * > viable;
        for (auto &entry : entries) {
            if (entry.count >= 2 && entry.size >= kMinRepeatSize) { viable.push_back(&entry); }
        }

        if (viable.empty()) {
            return Ok(PassResult{ .decision = PassDecision::kNotApplicable });
        }

        // Sort by impact: benefit = (count - 1) * size, descending.
        // Tie-break by larger size, then deeper (higher preorder), then
        // higher count.
        std::sort(viable.begin(), viable.end(), [](const auto *a, const auto *b) {
            auto benefit_a = static_cast< uint64_t >(a->count - 1) * a->size;
            auto benefit_b = static_cast< uint64_t >(b->count - 1) * b->size;
            if (benefit_a != benefit_b) { return benefit_a > benefit_b; }
            if (a->size != b->size) { return a->size > b->size; }
            if (a->first_preorder != b->first_preorder) {
                return a->first_preorder > b->first_preorder;
            }
            return a->count > b->count;
        });

        // Greedy non-overlapping selection, bounded by variable budget
        // (capped at 8 outer vars to avoid 2^N signature blowups).
        const uint32_t lift_max_vars = std::min< uint32_t >(ctx.opts.max_vars, 8U);
        auto var_budget = lift_max_vars > original_var_count
            ? lift_max_vars - original_var_count
            : 0U;

        std::vector< const RepeatEntry * > selected;
        for (const auto *cand : viable) {
            if (selected.size() >= var_budget) { break; }
            bool overlaps = false;
            for (const auto *sel : selected) {
                if (IsAncestorOf(sel->first_occurrence, cand->first_occurrence)
                    || IsAncestorOf(cand->first_occurrence, sel->first_occurrence))
                {
                    overlaps = true;
                    break;
                }
            }
            if (!overlaps) { selected.push_back(cand); }
        }

        if (selected.empty()) {
            return Ok(PassResult{ .decision = PassDecision::kNotApplicable });
        }

        // Build DeduplicatedAtom vector for replacement.
        std::vector< DeduplicatedAtom > atoms;
        atoms.reserve(selected.size());
        for (size_t i = 0; i < selected.size(); ++i) {
            auto vi = original_var_count + static_cast< uint32_t >(i);
            atoms.push_back(
                DeduplicatedAtom{
                    .subtree       = selected[i]->first_occurrence,
                    .hash          = selected[i]->hash,
                    .virtual_index = vi,
                }
            );
        }

        // Build outer expression by replacing repeated subtrees.
        auto outer_expr = ReplaceRepeatsWithVirtual(*ast.expr, atoms);

        // Build extended variable list: original vars + virtual vars.
        std::vector< std::string > outer_vars = vars;
        auto virtual_names = AllocateFreshVirtualNames(vars, "r", selected.size());
        outer_vars.insert(
            outer_vars.end(), std::make_move_iterator(virtual_names.begin()),
            std::make_move_iterator(virtual_names.end())
        );

        // Build bindings from the atoms.
        std::vector< LiftedBinding > bindings;
        bindings.reserve(atoms.size());
        for (const auto &atom : atoms) {
            std::vector< uint32_t > support;
            CollectVarSupport(*atom.subtree, support);

            bindings.push_back(
                LiftedBinding{
                    .kind             = LiftedValueKind::kRepeatedSubexpression,
                    .outer_var_index  = atom.virtual_index,
                    .subtree          = CloneExpr(*atom.subtree),
                    .structural_hash  = atom.hash,
                    .original_support = std::move(support),
                }
            );
        }

        // Boolean signature for the outer expression.
        auto outer_num_vars = static_cast< uint32_t >(outer_vars.size());
        auto outer_sig = EvaluateBooleanSignature(*outer_expr, outer_num_vars, ctx.bitwidth);

        // Source signature for verification.
        auto source_sig = EvaluateBooleanSignature(*ast.expr, original_var_count, ctx.bitwidth);

        auto baseline_cost = ComputeCost(*ast.expr).cost;

        // Emit the skeleton.
        WorkItem skel_item;
        skel_item.payload = LiftedSkeletonPayload{
            .outer_expr = std::move(outer_expr),
            .outer_ctx =
                AstSolveContext{
                                .vars      = std::move(outer_vars),
                                .evaluator = std::nullopt,
                                .input_sig = std::move(outer_sig),
                                },
            .bindings           = std::move(bindings),
            .original_var_count = original_var_count,
            .baseline_cost      = baseline_cost,
            .source_sig         = std::move(source_sig),
            .original_ctx =
                AstSolveContext{
                                .vars      = vars,
                                .evaluator = active_eval,
                                },
        };
        skel_item.features    = item.features;
        skel_item.metadata    = item.metadata;
        skel_item.depth       = item.depth;
        skel_item.rewrite_gen = item.rewrite_gen;
        skel_item.history     = item.history;
        if (item.group_id.has_value()) {
            AcquireHandle(ctx.competition_groups, *item.group_id);
            skel_item.group_id = item.group_id;
        }

        PassResult result;
        result.decision    = PassDecision::kAdvance;
        result.disposition = ItemDisposition::kRetainCurrent;
        result.next.push_back(std::move(skel_item));
        return Ok(std::move(result));
    }

} // namespace cobra
