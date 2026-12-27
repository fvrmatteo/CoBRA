#include "cobra/core/MixedProductRewriter.h"
#include "cobra/core/BitWidth.h"
#include "cobra/core/Classification.h"
#include "cobra/core/Classifier.h"
#include "cobra/core/Expr.h"
#include "cobra/core/ExprUtils.h"
#include "cobra/core/ExprTraversal.h"
#include "cobra/core/Trace.h"
#include <cstdint>
#include <unordered_map>
#include <vector>
#include <memory>
#include <utility>

namespace cobra {

#if COBRA_NONRECURSIVE

    uint32_t NodeCount(const Expr &expr) {
        return static_cast< uint32_t >(CountNodes(expr));
    }

#else

    uint32_t NodeCount(const Expr &expr) {
        uint32_t count = 1;
        for (const auto &child : expr.children) { count += NodeCount(*child); }
        return count;
    }

#endif

    namespace {

        // Context for top-down walk: are we inside a mixed-product
        // or bitwise-over-arithmetic context?
        struct RewriteContext
        {
            bool in_mixed_product      = false;
            bool in_bitwise_over_arith = false;
        };

        bool IsInUnsupportedContext(const RewriteContext &ctx) {
            return ctx.in_mixed_product || ctx.in_bitwise_over_arith;
        }

        // Bottom-up O(N) summary per AST node replacing repeated O(N) top-down
        // `HasVarDep`, `HasNonleafBitwise`, and `HasArithVar` traversals.
        struct NodeProps
        {
            bool has_var        = false;
            bool has_nonleaf_bw = false;
            bool has_arith_var  = false;
        };

        using PropsMap = std::unordered_map< const Expr *, NodeProps >;

        NodeProps ComputeProps(const Expr &expr, PropsMap &props) {
            NodeProps p;
            if (expr.kind == Expr::Kind::kVariable) {
                p.has_var = true;
            }
            const bool is_bw = expr.kind == Expr::Kind::kAnd || expr.kind == Expr::Kind::kOr
                || expr.kind == Expr::Kind::kXor || expr.kind == Expr::Kind::kNot;
            const bool is_arith = expr.kind == Expr::Kind::kAdd || expr.kind == Expr::Kind::kMul
                || expr.kind == Expr::Kind::kNeg;
            for (const auto &child : expr.children) {
                const NodeProps cp = ComputeProps(*child, props);
                p.has_var |= cp.has_var;
                p.has_nonleaf_bw |= cp.has_nonleaf_bw;
                p.has_arith_var |= cp.has_arith_var;
            }
            if (is_bw && p.has_var) {
                p.has_nonleaf_bw = true;
            }
            if (is_arith && p.has_var) {
                p.has_arith_var = true;
            }
            props.emplace(&expr, p);
            return p;
        }

        RewriteContext ChildContext(const Expr &expr, const RewriteContext &ctx, const PropsMap &props) {
            RewriteContext child_ctx = ctx;

            if (expr.kind == Expr::Kind::kMul && expr.children.size() == 2) {
                const auto &lp = props.at(expr.children[0].get());
                const auto &rp = props.at(expr.children[1].get());
                if ((lp.has_nonleaf_bw || rp.has_nonleaf_bw) && lp.has_var && rp.has_var) {
                    child_ctx.in_mixed_product = true;
                }
            }

            if ((expr.kind == Expr::Kind::kAnd || expr.kind == Expr::Kind::kOr
                 || expr.kind == Expr::Kind::kXor)
                && expr.children.size() == 2)
            {
                if (props.at(expr.children[0].get()).has_arith_var
                    || props.at(expr.children[1].get()).has_arith_var)
                {
                    child_ctx.in_bitwise_over_arith = true;
                }
            }

            if (expr.kind == Expr::Kind::kNot && !expr.children.empty()) {
                if (props.at(expr.children[0].get()).has_arith_var) {
                    child_ctx.in_bitwise_over_arith = true;
                }
            }

            return child_ctx;
        }

        bool IsRewriteableSite(const Expr &expr, const RewriteContext &child_ctx) {
            return expr.kind == Expr::Kind::kXor && expr.children.size() == 2
                && IsInUnsupportedContext(child_ctx);
        }

        uint32_t CountSitesImpl(const Expr &expr, const RewriteContext &ctx, const PropsMap &props) {
            uint32_t count = 0;
            const RewriteContext child_ctx = ChildContext(expr, ctx, props);
            if (IsRewriteableSite(expr, child_ctx)) {
                count += 1;
            }
            for (const auto &c : expr.children) { count += CountSitesImpl(*c, child_ctx, props); }
            return count;
        }

        // Apply XOR lowering in unsupported contexts:
        //   x ^ y -> x + y - 2*(x & y)
        //
        // `node_limit` is enforced during the bottom-up walk to prevent exponential
        // allocation on deeply nested XOR chains.
        // NOLINTNEXTLINE(readability-identifier-naming)
        std::unique_ptr< Expr > ApplyXorLoweringImpl(
            std::unique_ptr< Expr > expr, const RewriteContext &ctx, const PropsMap &props,
            uint64_t node_limit, uint64_t &nodes, bool &aborted
        ) {
            nodes = 0;
            if (aborted) { return expr; }
            const RewriteContext child_ctx = ChildContext(*expr, ctx, props);

            // Recurse into children first (bottom-up)
            std::vector< uint64_t > child_nodes;
            child_nodes.reserve(expr->children.size());
            uint64_t subtree = 1;
            for (auto &c : expr->children) {
                uint64_t produced = 0;
                c = ApplyXorLoweringImpl(
                    std::move(c), child_ctx, props, node_limit, produced, aborted
                );
                if (aborted) { return expr; }
                child_nodes.push_back(produced);
                subtree += produced;
            }

            // Apply XOR lowering if in unsupported context
            if (expr->kind == Expr::Kind::kXor && IsInUnsupportedContext(child_ctx)
                && expr->children.size() == 2)
            {
                const uint64_t lowered = (2 * (child_nodes[0] + child_nodes[1])) + 6;
                if (lowered > node_limit) {
                    aborted = true;
                    return expr;
                }
                COBRA_TRACE("MixedRewriter", "  XOR lowering: x^y -> x+y-2*(x&y)");
                auto lhs  = CloneExpr(*expr->children[0]);
                auto rhs  = CloneExpr(*expr->children[1]);
                auto lhs2 = CloneExpr(*expr->children[0]);
                auto rhs2 = CloneExpr(*expr->children[1]);

                auto sum         = Expr::Add(std::move(lhs), std::move(rhs));
                auto and_term    = Expr::BitwiseAnd(std::move(lhs2), std::move(rhs2));
                auto two_and     = Expr::Mul(Expr::Constant(2), std::move(and_term));
                auto neg_two_and = Expr::Negate(std::move(two_and));
                nodes            = lowered;
                return Expr::Add(std::move(sum), std::move(neg_two_and));
            }

            if (subtree > node_limit) {
                aborted = true;
                return expr;
            }
            nodes = subtree;
            return expr;
        }

    } // namespace

    uint32_t CountRewriteableSites(const Expr &expr) {
        PropsMap props;
        ComputeProps(expr, props);
        const RewriteContext kCtx;
        return CountSitesImpl(expr, kCtx, props);
    }

    RewriteResult RewriteMixedProducts(
        std::unique_ptr< Expr > expr, const RewriteOptions &opts
    ) { // NOLINT(readability-identifier-naming)
        auto cls = ClassifyStructural(*expr);
        if (HasFlag(cls.flags, kSfHasUnknownShape)
            || !HasFlag(cls.flags, kSfHasMixedProduct | kSfHasBitwiseOverArith))
        {
            return { .expr = std::move(expr), .rounds_applied = 0, .structure_changed = false };
        }

        const uint32_t initial_sites = CountRewriteableSites(*expr);
        if (initial_sites == 0) {
            return { .expr = std::move(expr), .rounds_applied = 0, .structure_changed = false };
        }

        const uint32_t initial_count = NodeCount(*expr);
        auto old_flags               = cls.flags & kUnsupportedFlagMask;
        auto old_sites               = initial_sites;
        COBRA_TRACE(
            "MixedRewriter",
            "RewriteMixedProducts: max_rounds={} max_growth={} initial_nodes={} "
            "initial_sites={}",
            opts.max_rounds, opts.max_node_growth, initial_count, old_sites
        );

        RewriteResult result;
        result.expr              = std::move(expr);
        result.rounds_applied    = 0;
        result.structure_changed = false;

        const uint64_t node_limit =
            static_cast< uint64_t >(initial_count) * static_cast< uint64_t >(opts.max_node_growth);

        for (uint32_t round = 1; round <= opts.max_rounds; ++round) {
            auto cloned = CloneExpr(*result.expr);
            PropsMap props;
            ComputeProps(*cloned, props);
            const RewriteContext ctx;
            uint64_t produced = 0;
            bool aborted      = false;
            auto new_expr     = ApplyXorLoweringImpl(
                std::move(cloned), ctx, props, node_limit, produced, aborted
            );
            if (aborted) {
                COBRA_TRACE(
                    "MixedRewriter", "Round {}: ABORT - node growth exceeded during rewrite", round
                );
                break;
            }

            const uint32_t new_count = NodeCount(*new_expr);
            if (new_count > initial_count * opts.max_node_growth) {
                COBRA_TRACE(
                    "MixedRewriter", "Round {}: ABORT — node growth exceeded ({}>{})", round,
                    new_count, initial_count * opts.max_node_growth
                );
                break;
            }

            auto new_cls   = ClassifyStructural(*new_expr);
            auto new_flags = new_cls.flags & kUnsupportedFlagMask;
            auto new_sites = CountRewriteableSites(*new_expr);
            COBRA_TRACE(
                "MixedRewriter", "Round {}: nodes={} sites={} flags=0x{:x}", round, new_count,
                new_sites, static_cast< uint32_t >(new_flags)
            );

            // Safety: reject if new unsupported flags appeared
            if ((new_flags & ~old_flags) != StructuralFlag{ 0 }) {
                COBRA_TRACE(
                    "MixedRewriter", "Round {}: ABORT — new unsupported flags appeared", round
                );
                break;
            }

            // Progress check
            const bool coarse_progress =
                (new_flags != old_flags) && ((new_flags & old_flags) == new_flags);
            const bool fine_progress = (new_sites < old_sites);
            COBRA_TRACE(
                "MixedRewriter", "Round {}: coarse_progress={} fine_progress={}", round,
                coarse_progress, fine_progress
            );

            if (!coarse_progress && !fine_progress) {
                COBRA_TRACE("MixedRewriter", "Round {}: STOP — no progress", round);
                break;
            }

            result.expr              = std::move(new_expr);
            old_flags                = new_flags;
            old_sites                = new_sites;
            result.structure_changed = true;
            result.rounds_applied    = round;

            if (new_sites == 0) {
                COBRA_TRACE("MixedRewriter", "Round {}: no rewriteable sites — done", round);
                break;
            }
        }

        COBRA_TRACE(
            "MixedRewriter", "RewriteMixedProducts: total_rounds={} changed={}",
            result.rounds_applied, result.structure_changed
        );
        return result;
    }

} // namespace cobra
