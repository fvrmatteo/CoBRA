#include "Orchestrator.h"
#include "OrchestratorPasses.h"
#include "SemilinearPasses.h"
#include "SignaturePasses.h"
#include "SimplifierInternal.h"
#include "cobra/core/AuxVarEliminator.h"
#include "cobra/core/BitWidth.h"
#include "cobra/core/Classifier.h"
#include "cobra/core/DynamicMask.h"
#include "cobra/core/ExprCost.h"
#include "cobra/core/ExprUtils.h"
#include "cobra/core/PatternMatcher.h"
#include "cobra/core/Profile.h"
#include "cobra/core/RingProof.h"
#include "cobra/core/ShiftLifting.h"
#include "cobra/core/SignatureChecker.h"
#include "cobra/core/SignatureEval.h"
#include "cobra/core/SignatureSimplifier.h"
#include "cobra/core/Simplifier.h"
#include "cobra/core/SimplifyOutcome.h"
#include "cobra/core/Trace.h"

#include <algorithm>
#include <bit>
#include <optional>
#include <unordered_map>
#include <unordered_set>

namespace cobra {

    StateKind GetStateKind(const StateData &data) {
        return std::visit(
            []< typename T >(const T &) -> StateKind {
                if constexpr (std::is_same_v< T, AstPayload >) {
                    return StateKind::kFoldedAst;
                } else if constexpr (std::is_same_v< T, SignatureStatePayload >) {
                    return StateKind::kSignatureState;
                } else if constexpr (std::is_same_v< T, SignatureCoeffStatePayload >) {
                    return StateKind::kSignatureCoeffState;
                } else if constexpr (std::is_same_v< T, CoreCandidatePayload >) {
                    return StateKind::kCoreCandidate;
                } else if constexpr (std::is_same_v< T, RemainderStatePayload >) {
                    return StateKind::kRemainderState;
                } else if constexpr (std::is_same_v< T, NormalizedSemilinearPayload >) {
                    return StateKind::kSemilinearNormalizedIr;
                } else if constexpr (std::is_same_v< T, CheckedSemilinearPayload >) {
                    return StateKind::kSemilinearCheckedIr;
                } else if constexpr (std::is_same_v< T, RewrittenSemilinearPayload >) {
                    return StateKind::kSemilinearRewrittenIr;
                } else if constexpr (std::is_same_v< T, LiftedSkeletonPayload >) {
                    return StateKind::kLiftedSkeleton;
                } else if constexpr (std::is_same_v< T, CompetitionResolvedPayload >) {
                    return StateKind::kCompetitionResolved;
                } else {
                    return StateKind::kCandidateExpr;
                }
            },
            data
        );
    }

    StateFingerprint ComputeFingerprint(const WorkItem &item, uint32_t bitwidth) {
        StateFingerprint fp;
        fp.kind       = GetStateKind(item.payload);
        fp.bitwidth   = bitwidth;
        fp.provenance = item.features.provenance;

        // Fold Phase 3 control state into signature-family hashes so
        // the pass-attempt cache distinguishes subproblems that share
        // the same signature but differ in group, recursion depth,
        // or evaluator (residual-origin children).
        auto fold_control = [&](size_t h) -> size_t {
            h = detail::hash_combine(
                h, std::hash< uint32_t >{}(item.group_id.value_or(UINT32_MAX))
            );
            h = detail::hash_combine(h, std::hash< uint8_t >{}(item.signature_recursion_depth));
            h = detail::hash_combine(
                h, std::hash< bool >{}(item.evaluator_override.has_value())
            );
            return h;
        };

        std::visit(
            [&fp, &fold_control, &item](const auto &payload) {
                using T = std::decay_t< decltype(payload) >;
                if constexpr (std::is_same_v< T, AstPayload >) {
                    size_t h = std::hash< Expr >{}(*payload.expr);
                    if (payload.solve_ctx.has_value()) {
                        for (const auto &v : payload.solve_ctx->vars) {
                            h = detail::hash_combine(h, std::hash< std::string >{}(v));
                        }
                        h = detail::hash_combine(
                            h, std::hash< bool >{}(payload.solve_ctx->evaluator.has_value())
                        );
                        for (uint64_t s : payload.solve_ctx->input_sig) {
                            h = detail::hash_combine(h, std::hash< uint64_t >{}(s));
                        }
                    }
                    h = detail::hash_combine(
                        h, std::hash< uint32_t >{}(item.group_id.value_or(UINT32_MAX))
                    );
                    fp.payload_hash = h;
                    fp.vars         = {};
                } else if constexpr (std::is_same_v< T, SignatureStatePayload >) {
                    size_t h = std::hash< size_t >{}(payload.ctx.sig.size());
                    for (uint64_t v : payload.ctx.sig) {
                        h = detail::hash_combine(h, std::hash< uint64_t >{}(v));
                    }
                    fp.payload_hash = fold_control(h);
                    fp.vars         = payload.ctx.real_vars;
                } else if constexpr (std::is_same_v< T, SignatureCoeffStatePayload >) {
                    size_t h = std::hash< size_t >{}(payload.ctx.sig.size());
                    for (uint64_t v : payload.ctx.sig) {
                        h = detail::hash_combine(h, std::hash< uint64_t >{}(v));
                    }
                    for (uint64_t c : payload.coeffs) {
                        h = detail::hash_combine(h, std::hash< uint64_t >{}(c));
                    }
                    fp.payload_hash = fold_control(h);
                    fp.vars         = payload.ctx.real_vars;
                } else if constexpr (std::is_same_v< T, CoreCandidatePayload >) {
                    size_t h = std::hash< Expr >{}(*payload.core_expr);
                    h        = detail::hash_combine(
                        h,
                        std::hash< uint8_t >{}(static_cast< uint8_t >(payload.extractor_kind))
                    );
                    h = detail::hash_combine(h, std::hash< uint8_t >{}(payload.degree_used));
                    for (const auto &v : payload.target.vars) {
                        h = detail::hash_combine(h, std::hash< std::string >{}(v));
                    }
                    for (uint32_t r : payload.target.remap_support) {
                        h = detail::hash_combine(h, std::hash< uint32_t >{}(r));
                    }
                    fp.payload_hash = h;
                    fp.vars         = {};
                } else if constexpr (std::is_same_v< T, RemainderStatePayload >) {
                    size_t h = std::hash< uint8_t >{}(static_cast< uint8_t >(payload.origin));
                    if (payload.prefix_expr) {
                        h = detail::hash_combine(h, std::hash< Expr >{}(*payload.prefix_expr));
                    } else {
                        h = detail::hash_combine(h, std::hash< uint64_t >{}(0xDEAD));
                    }
                    for (uint64_t v : payload.remainder_sig) {
                        h = detail::hash_combine(h, std::hash< uint64_t >{}(v));
                    }
                    for (uint32_t s : payload.remainder_support) {
                        h = detail::hash_combine(h, std::hash< uint32_t >{}(s));
                    }
                    h = detail::hash_combine(h, std::hash< bool >{}(payload.is_boolean_null));
                    h = detail::hash_combine(h, std::hash< uint8_t >{}(payload.degree_floor));
                    for (const auto &v : payload.target.vars) {
                        h = detail::hash_combine(h, std::hash< std::string >{}(v));
                    }
                    for (uint32_t r : payload.target.remap_support) {
                        h = detail::hash_combine(h, std::hash< uint32_t >{}(r));
                    }
                    h = detail::hash_combine(
                        h, std::hash< uint32_t >{}(item.group_id.value_or(UINT32_MAX))
                    );
                    fp.payload_hash = h;
                    fp.vars         = {};
                } else if constexpr (std::is_same_v< T, NormalizedSemilinearPayload >
                                     || std::is_same_v< T, CheckedSemilinearPayload >
                                     || std::is_same_v< T, RewrittenSemilinearPayload >)
                {
                    auto key        = BuildSemilinearFingerprintKey(payload.ctx.ir);
                    fp.payload_hash = std::hash< SemilinearFingerprintKey >{}(key);
                    fp.vars         = {};
                } else if constexpr (std::is_same_v< T, LiftedSkeletonPayload >) {
                    size_t h = std::hash< Expr >{}(*payload.outer_expr);
                    for (const auto &v : payload.outer_ctx.vars) {
                        h = detail::hash_combine(h, std::hash< std::string >{}(v));
                    }
                    for (uint64_t s : payload.outer_ctx.input_sig) {
                        h = detail::hash_combine(h, std::hash< uint64_t >{}(s));
                    }
                    for (const auto &v : payload.original_ctx.vars) {
                        h = detail::hash_combine(h, std::hash< std::string >{}(v));
                    }
                    h = detail::hash_combine(
                        h, std::hash< bool >{}(payload.original_ctx.evaluator.has_value())
                    );
                    h = detail::hash_combine(
                        h, std::hash< uint32_t >{}(payload.original_var_count)
                    );
                    for (const auto &b : payload.bindings) {
                        h = detail::hash_combine(
                            h, std::hash< uint8_t >{}(static_cast< uint8_t >(b.kind))
                        );
                        h = detail::hash_combine(h, std::hash< uint32_t >{}(b.outer_var_index));
                        h = detail::hash_combine(h, std::hash< uint64_t >{}(b.structural_hash));
                    }
                    fp.payload_hash = h;
                    fp.vars         = {};
                } else if constexpr (std::is_same_v< T, CompetitionResolvedPayload >) {
                    fp.payload_hash = std::hash< uint32_t >{}(payload.group_id);
                    fp.vars         = {};
                } else {
                    // CandidatePayload
                    size_t h = detail::hash_combine(
                        std::hash< Expr >{}(*payload.expr),
                        std::hash< bool >{}(payload.needs_original_space_verification)
                    );
                    fp.payload_hash = h;
                    fp.vars         = payload.real_vars;
                }
            },
            item.payload
        );

        return fp;
    }

    SemilinearFingerprintKey BuildSemilinearFingerprintKey(const SemilinearIR &ir) {
        SemilinearFingerprintKey key;
        key.constant = ir.constant;
        key.bitwidth = ir.bitwidth;
        key.terms.reserve(ir.terms.size());
        for (const auto &t : ir.terms) {
            const auto &info = ir.atom_table[t.atom_id];
            key.terms.push_back(
                {
                    .coeff           = t.coeff,
                    .support         = info.key.support,
                    .truth_table     = info.key.truth_table,
                    .structural_hash = info.structural_hash,
                    .provenance      = info.provenance,
                }
            );
        }
        std::sort(key.terms.begin(), key.terms.end(), [](const auto &a, const auto &b) {
            if (a.coeff != b.coeff) {
                return a.coeff < b.coeff;
            }
            if (a.support != b.support) {
                return a.support < b.support;
            }
            if (a.truth_table != b.truth_table) {
                return a.truth_table < b.truth_table;
            }
            if (a.structural_hash != b.structural_hash) {
                return a.structural_hash < b.structural_hash;
            }
            return static_cast< int >(a.provenance) < static_cast< int >(b.provenance);
        });
        return key;
    }

    namespace {
        int BandOf(const WorkItem &item) {
            auto kind = GetStateKind(item.payload);
            if (kind == StateKind::kCandidateExpr || kind == StateKind::kCompetitionResolved) {
                return 0;
            }
            // Prioritize the fast Semilinear pipeline over the 2^N Signature
            // pipeline so semilinear expressions solve directly without first
            // fanning out into signature + decomposition passes.
            if (kind == StateKind::kSemilinearNormalizedIr
                || kind == StateKind::kSemilinearCheckedIr
                || kind == StateKind::kSemilinearRewrittenIr)
            {
                return 1;
            }
            if (std::holds_alternative< AstPayload >(item.payload)
                && item.features.provenance == Provenance::kOriginal
                && item.features.classification
                && item.features.classification->semantic == SemanticClass::kSemilinear)
            {
                return 1;
            }
            return 2;
        }

        // Sub-band within band 0: kCandidateExpr = 0, kCompetitionResolved = 1.
        int SubBandOf(const WorkItem &item) {
            auto kind = GetStateKind(item.payload);
            if (kind == StateKind::kCandidateExpr) {
                return 0;
            }
            if (kind == StateKind::kCompetitionResolved) {
                return 1;
            }
            return 2;
        }

        bool IsBetterPriority(const WorkItem &a, const WorkItem &b) {
            int band_a = BandOf(a);
            int band_b = BandOf(b);
            if (band_a != band_b) {
                return band_a < band_b;
            }
            int sub_a = SubBandOf(a);
            int sub_b = SubBandOf(b);
            if (sub_a != sub_b) {
                return sub_a < sub_b;
            }
            if (a.depth != b.depth) {
                return a.depth < b.depth;
            }
            if (a.features.provenance != b.features.provenance) {
                return a.features.provenance < b.features.provenance;
            }
            if (a.history.size() != b.history.size()) {
                return a.history.size() < b.history.size();
            }
            return false;
        }
    } // namespace

} // namespace cobra

size_t
std::hash< cobra::StateFingerprint >::operator()(const cobra::StateFingerprint &fp) const {
    using cobra::detail::hash_combine;
    size_t h = std::hash< uint64_t >{}(fp.payload_hash);
    h        = hash_combine(h, std::hash< int >{}(static_cast< int >(fp.kind)));
    h        = hash_combine(h, std::hash< uint32_t >{}(fp.bitwidth));
    h        = hash_combine(h, std::hash< int >{}(static_cast< int >(fp.provenance)));
    for (const auto &v : fp.vars) {
        h = hash_combine(h, std::hash< std::string >{}(v));
    }
    return h;
}

size_t std::hash< cobra::SemilinearFingerprintKey >::operator()(
    const cobra::SemilinearFingerprintKey &key
) const {
    using cobra::detail::hash_combine;
    size_t h = std::hash< uint64_t >{}(key.constant);
    h        = hash_combine(h, std::hash< uint32_t >{}(key.bitwidth));
    for (const auto &t : key.terms) {
        h = hash_combine(h, std::hash< uint64_t >{}(t.coeff));
        for (auto s : t.support) {
            h = hash_combine(h, std::hash< uint32_t >{}(s));
        }
        for (auto v : t.truth_table) {
            h = hash_combine(h, std::hash< uint64_t >{}(v));
        }
        h = hash_combine(h, std::hash< uint64_t >{}(t.structural_hash));
        h = hash_combine(h, std::hash< int >{}(static_cast< int >(t.provenance)));
    }
    return h;
}

namespace cobra {

    void PassAttemptCache::Record(const StateFingerprint &fp, PassId pass) {
        cache_[fp] |= (uint64_t{ 1 } << static_cast< uint8_t >(pass));
    }

    bool PassAttemptCache::HasAttempted(const StateFingerprint &fp, PassId pass) const {
        auto it = cache_.find(fp);
        if (it == cache_.end()) {
            return false;
        }
        return (it->second & (uint64_t{ 1 } << static_cast< uint8_t >(pass))) != 0;
    }

    void Worklist::Push(WorkItem item) {
        items_.push_back(Entry{ next_seq_++, std::move(item) });
        std::push_heap(items_.begin(), items_.end(), [](const Entry &a, const Entry &b) {
            // std::push_heap puts the largest element at front; return true when `b`
            // has strictly better priority than `a` (or equal priority and earlier seq).
            if (IsBetterPriority(a.item, b.item)) {
                return false;
            }
            if (IsBetterPriority(b.item, a.item)) {
                return true;
            }
            return a.seq > b.seq;
        });
        high_water_ = std::max(high_water_, items_.size());
    }

    WorkItem Worklist::Pop() {
        std::pop_heap(items_.begin(), items_.end(), [](const Entry &a, const Entry &b) {
            if (IsBetterPriority(a.item, b.item)) {
                return false;
            }
            if (IsBetterPriority(b.item, a.item)) {
                return true;
            }
            return a.seq > b.seq;
        });
        WorkItem result = std::move(items_.back().item);
        items_.pop_back();
        return result;
    }

    bool Worklist::Empty() const { return items_.empty(); }

    size_t Worklist::Size() const { return items_.size(); }

    size_t Worklist::HighWaterMark() const { return high_water_; }

    // ---------------------------------------------------------------
    // SelectNextPass — DAG-aware priority scheduler
    // ---------------------------------------------------------------

    namespace {

        bool IsSemilinearPass(PassId id) {
            return id >= PassId::kSemilinearNormalize && id <= PassId::kSemilinearReconstruct;
        }

        struct FoldedAstPassEntry
        {
            PassId id;
            uint64_t prereq_mask;
            uint8_t priority;
            bool is_structural_transform;
        };

        constexpr uint64_t Bit(PassId p) {
            return static_cast< uint64_t >(1) << static_cast< uint8_t >(p);
        }

        constexpr FoldedAstPassEntry kFoldedAstPasses[] = {
            {        PassId::kBuildSignatureState,                                0,  0, false },
            {     PassId::kPrepareDirectRemainder,                                0,  1, false },
            // Try the masked-product rewrite before direct product extraction
            // can return the original encoding as a verified top-level winner.
            {    PassId::kProductIdentityCollapse,                                0,  2,  true },
            {         PassId::kExtractProductCore,                                0,  3, false },
            {          PassId::kExtractPolyCoreD2,                                0,  4, false },
            {        PassId::kExtractTemplateCore,                                0,  5, false },
            {          PassId::kExtractPolyCoreD3,                                0,  6, false },
            {          PassId::kExtractPolyCoreD4,                                0,  7, false },
            {        PassId::kLiftArithmeticAtoms,                                0,  8, false },
            { PassId::kLiftRepeatedSubexpressions,                                0,  9, false },
            {            PassId::kOperandSimplify, Bit(PassId::kExtractProductCore), 10,  true },
            {                PassId::kXorLowering,                                0, 11,  true },
        };

        struct ResidualPassEntry
        {
            PassId id;
            uint64_t prereq_mask;
            uint8_t priority;
        };

        // Direct boolean-null: ghost-first
        constexpr ResidualPassEntry kDirectBooleanNullSolvers[] = {
            {                  PassId::kResidualGhost, 0, 0 },
            {          PassId::kResidualFactoredGhost, 0, 1 },
            { PassId::kResidualFactoredGhostEscalated, 0, 2 },
            {           PassId::kResidualPolyRecovery, 0, 3 },
            {               PassId::kResidualTemplate, 0, 4 },
        };

        // Core-derived boolean-null: poly-first
        constexpr ResidualPassEntry kCoreBooleanNullSolvers[] = {
            {  PassId::kResidualPolyRecovery, 0, 0 },
            {         PassId::kResidualGhost, 0, 1 },
            { PassId::kResidualFactoredGhost, 0, 2 },
            {      PassId::kResidualTemplate, 0, 3 },
        };

        // Core-derived standard: supported-first
        constexpr ResidualPassEntry kCoreStandardSolvers[] = {
            {    PassId::kResidualSupported, 0, 0 },
            { PassId::kResidualPolyRecovery, 0, 1 },
            {     PassId::kResidualTemplate, 0, 2 },
        };

    } // namespace

    std::optional< PassId > SelectNextPass(
        const WorkItem &item, const OrchestratorPolicy &policy, uint32_t verifications_used,
        const PassAttemptCache &cache, const StateFingerprint *precomputed_fp
    ) {
        auto kind = GetStateKind(item.payload);
        const StateFingerprint computed_fp =
            precomputed_fp != nullptr ? StateFingerprint{} : ComputeFingerprint(item, 64);
        const StateFingerprint &fp = precomputed_fp != nullptr ? *precomputed_fp : computed_fp;

        // 1. Candidate → kVerifyCandidate
        if (kind == StateKind::kCandidateExpr) {
            auto pass = PassId::kVerifyCandidate;
            if (verifications_used >= policy.max_candidates) {
                return std::nullopt;
            }
            if ((item.attempted_mask & Bit(pass)) != 0) {
                return std::nullopt;
            }
            if (cache.HasAttempted(fp, pass)) {
                return std::nullopt;
            }
            return pass;
        }

        // 2. SignatureState → technique DAG passes
        if (kind == StateKind::kSignatureState) {
            static constexpr struct
            {
                PassId id;
                uint8_t priority;
            } kSignatureStatePasses[] = {
                {         PassId::kSignaturePatternMatch, 0 },
                {                  PassId::kSignatureAnf, 1 },
                {             PassId::kPrepareCoeffModel, 2 },
                { PassId::kSignatureMultivarPolyRecovery, 3 },
                {     PassId::kSignatureBitwiseDecompose, 4 },
                {      PassId::kSignatureHybridDecompose, 5 },
            };

            for (const auto &entry : kSignatureStatePasses) {
                if ((item.attempted_mask & Bit(entry.id)) != 0) {
                    continue;
                }
                if (cache.HasAttempted(fp, entry.id)) {
                    continue;
                }
                return entry.id;
            }
            return std::nullopt;
        }

        // 2b. SignatureCoeffState → technique pass table
        if (kind == StateKind::kSignatureCoeffState) {
            static constexpr struct
            {
                PassId id;
                uint8_t priority;
            } kSignatureCoeffPasses[] = {
                {          PassId::kSignatureCobCandidate, 0 },
                { PassId::kSignatureSingletonPolyRecovery, 1 },
            };

            for (const auto &entry : kSignatureCoeffPasses) {
                if ((item.attempted_mask & Bit(entry.id)) != 0) {
                    continue;
                }
                if (cache.HasAttempted(fp, entry.id)) {
                    continue;
                }
                return entry.id;
            }
            return std::nullopt;
        }

        // 3. CoreCandidate → kPrepareRemainderFromCore
        if (kind == StateKind::kCoreCandidate) {
            auto pass = PassId::kPrepareRemainderFromCore;
            if ((item.attempted_mask & Bit(pass)) != 0) {
                return std::nullopt;
            }
            if (cache.HasAttempted(fp, pass)) {
                return std::nullopt;
            }
            return pass;
        }

        // 4. RemainderState → iterate residual solver table
        if (kind == StateKind::kRemainderState) {
            const auto &residual = std::get< RemainderStatePayload >(item.payload);

            const ResidualPassEntry *table = nullptr;
            size_t table_size              = 0;

            if (residual.origin == RemainderOrigin::kDirectBooleanNull) {
                table      = kDirectBooleanNullSolvers;
                table_size = std::size(kDirectBooleanNullSolvers);
            } else if (residual.is_boolean_null) {
                table      = kCoreBooleanNullSolvers;
                table_size = std::size(kCoreBooleanNullSolvers);
            } else {
                table      = kCoreStandardSolvers;
                table_size = std::size(kCoreStandardSolvers);
            }

            for (size_t i = 0; i < table_size; ++i) {
                const auto &entry = table[i];
                if ((item.attempted_mask & Bit(entry.id)) != 0) {
                    continue;
                }
                if (cache.HasAttempted(fp, entry.id)) {
                    continue;
                }
                return entry.id;
            }
            return std::nullopt;
        }

        // 5. SemilinearNormalizedIr → kSemilinearCheck
        if (kind == StateKind::kSemilinearNormalizedIr) {
            auto pass = PassId::kSemilinearCheck;
            if ((item.attempted_mask & Bit(pass)) != 0) {
                return std::nullopt;
            }
            if (cache.HasAttempted(fp, pass)) {
                return std::nullopt;
            }
            return pass;
        }

        // 6. SemilinearCheckedIr → kSemilinearRewrite
        if (kind == StateKind::kSemilinearCheckedIr) {
            auto pass = PassId::kSemilinearRewrite;
            if ((item.attempted_mask & Bit(pass)) != 0) {
                return std::nullopt;
            }
            if (cache.HasAttempted(fp, pass)) {
                return std::nullopt;
            }
            return pass;
        }

        // 7. SemilinearRewrittenIr → kSemilinearReconstruct
        if (kind == StateKind::kSemilinearRewrittenIr) {
            auto pass = PassId::kSemilinearReconstruct;
            if ((item.attempted_mask & Bit(pass)) != 0) {
                return std::nullopt;
            }
            if (cache.HasAttempted(fp, pass)) {
                return std::nullopt;
            }
            return pass;
        }

        // 7b. CompetitionResolved → kResolveCompetition
        if (kind == StateKind::kCompetitionResolved) {
            auto pass = PassId::kResolveCompetition;
            if ((item.attempted_mask & Bit(pass)) != 0) {
                return std::nullopt;
            }
            if (cache.HasAttempted(fp, pass)) {
                return std::nullopt;
            }
            return pass;
        }

        // 7c. LiftedSkeleton → kPrepareLiftedOuterSolve
        if (kind == StateKind::kLiftedSkeleton) {
            auto pass = PassId::kPrepareLiftedOuterSolve;
            if ((item.attempted_mask & Bit(pass)) != 0) {
                return std::nullopt;
            }
            if (cache.HasAttempted(fp, pass)) {
                return std::nullopt;
            }
            return pass;
        }

        // 8. Semilinear routing: original OR rewritten-with-solve_ctx
        {
            bool eligible_semilinear = false;
            if (item.features.provenance == Provenance::kOriginal
                && item.features.classification
                && item.features.classification->semantic == SemanticClass::kSemilinear)
            {
                eligible_semilinear = true;
            } else if (item.features.provenance == Provenance::kRewritten
                       && item.features.classification
                       && item.features.classification->semantic == SemanticClass::kSemilinear)
            {
                if (auto *ast = std::get_if< AstPayload >(&item.payload)) {
                    if (ast->solve_ctx.has_value()) {
                        eligible_semilinear = true;
                    }
                }
            }
            if (eligible_semilinear) {
                auto pass = PassId::kSemilinearNormalize;
                if ((item.attempted_mask & Bit(pass)) != 0) {
                    return std::nullopt;
                }
                if (cache.HasAttempted(fp, pass)) {
                    return std::nullopt;
                }
                return pass;
            }
            if (item.features.provenance == Provenance::kOriginal) {
                return std::nullopt;
            }
        }

        // 9. Non-original: must have classification and no unknown shape
        if (!item.features.classification) {
            return std::nullopt;
        }
        const auto &cls = *item.features.classification;
        if (HasFlag(cls.flags, kSfHasUnknownShape)) {
            return std::nullopt;
        }

        // 10. Non-exploration candidates → only kBuildSignatureState
        if (!IsFoldedAstExplorationCandidate(cls.flags)) {
            auto pass = PassId::kBuildSignatureState;
            if ((item.attempted_mask & Bit(pass)) != 0) {
                return std::nullopt;
            }
            if (cache.HasAttempted(fp, pass)) {
                return std::nullopt;
            }
            return pass;
        }

        // 11. Exploration candidates → iterate the pass table
        for (const auto &entry : kFoldedAstPasses) {
            if ((item.attempted_mask & Bit(entry.id)) != 0) {
                continue;
            }
            if ((item.attempted_mask & entry.prereq_mask) != entry.prereq_mask) {
                continue;
            }
            if (entry.is_structural_transform && item.rewrite_gen >= policy.max_rewrite_gen) {
                continue;
            }
            if (cache.HasAttempted(fp, entry.id)) {
                continue;
            }
            return entry.id;
        }

        // 12. No eligible pass
        return std::nullopt;
    }

    bool UnsupportedRankBetter(const UnsupportedCandidate &a, const UnsupportedCandidate &b) {
        // 1. Candidates (verification-failed) rank highest
        if (a.is_candidate_state != b.is_candidate_state) {
            return a.is_candidate_state;
        }
        // 2. Deeper depth
        if (a.depth != b.depth) {
            return a.depth > b.depth;
        }
        // 3. More rewrites
        if (a.rewrite_gen != b.rewrite_gen) {
            return a.rewrite_gen > b.rewrite_gen;
        }
        // 4. More passes attempted
        if (a.history_size != b.history_size) {
            return a.history_size > b.history_size;
        }
        // 5. Last PassId enum order
        if (a.last_pass != b.last_pass) {
            return a.last_pass > b.last_pass;
        }
        // 6. Prefer items with structural transform terminal evidence
        bool a_has_terminal = a.metadata.structural_transform_terminal.has_value();
        bool b_has_terminal = b.metadata.structural_transform_terminal.has_value();
        if (a_has_terminal != b_has_terminal) {
            return a_has_terminal;
        }
        if (a_has_terminal && b_has_terminal) {
            auto rank = [](ReasonCategory c) -> int {
                if (c == ReasonCategory::kVerifyFailed) {
                    return 2;
                }
                if (c == ReasonCategory::kRepresentationGap) {
                    return 1;
                }
                return 0;
            };
            int ra = rank(a.metadata.structural_transform_terminal->category);
            int rb = rank(b.metadata.structural_transform_terminal->category);
            if (ra != rb) {
                return ra > rb;
            }
        }
        return false;
    }

    // ---------------------------------------------------------------
    // Simplify — main orchestrator loop
    // ---------------------------------------------------------------

    namespace {

        struct OrchestratorResult
        {
            PassOutcome outcome;
            ItemMetadata metadata;
            RunMetadata run_metadata;
        };

        std::optional< OrchestratorResult >
        TryReducedPolynomialSeedOutcome(const WorkItem &sig_seed, OrchestratorContext &ctx) {
            auto fast_candidate = TryReducedPolynomialFastPath(sig_seed, ctx);
            if (!fast_candidate.has_value()) {
                return std::nullopt;
            }

            if (fast_candidate->needs_original_space_verification) {
                if (!ctx.evaluator) {
                    return std::nullopt;
                }

                auto check = internal::VerifyInOriginalSpace(
                    *ctx.evaluator, ctx.original_vars, fast_candidate->real_vars,
                    *fast_candidate->expr, ctx.bitwidth
                );
                if (!check.passed) {
                    return std::nullopt;
                }

                fast_candidate->verification = VerificationState::kVerified;
                fast_candidate->needs_original_space_verification = false;
            }

            ItemMetadata meta;
            meta.sig_vector   = fast_candidate->sig_vector;
            meta.verification = fast_candidate->verification;

            return OrchestratorResult{
                .outcome = PassOutcome::Success(
                    std::move(fast_candidate->expr), fast_candidate->real_vars,
                    fast_candidate->verification
                ),
                .metadata     = std::move(meta),
                .run_metadata = ctx.run_metadata,
            };
        }

        // Seed the worklist for the no-AST path (signature only).
        Result< std::optional< OrchestratorResult > > SeedNoAst(
            const std::vector< uint64_t > &sig, const std::vector< std::string > &vars,
            OrchestratorContext &ctx, Worklist &worklist
        ) {
            const auto num_vars = static_cast< uint32_t >(vars.size());

            // Constant pruning: accept a constant match only when
            // no evaluator is available or the evaluator confirms it
            // at full width.  Dirac expressions (zero on {0,1} but
            // nonzero at a single full-width point) would otherwise
            // be emitted as constant 0 without any full-width check.
            //
            // Verification contract: the result is marked kVerified
            // ONLY when an evaluator confirmed it at full width. With
            // no evaluator (no-AST + opts.evaluator unset), we still
            // accept the constant — it is correct on {0,1}^n by sig
            // construction — but mark it kUnverified so the caller
            // knows we never checked the full-width domain. Setting
            // kVerified in the no-evaluator branch was the silent-
            // accept bug: a Dirac sig would be emitted as Constant(0)
            // with verified=true.
            auto pm = MatchPattern(sig, num_vars, ctx.bitwidth);
            if (pm && (*pm)->kind == Expr::Kind::kConstant) {
                bool fw_ok       = true;
                bool fw_verified = false;
                if (ctx.evaluator) {
                    auto check =
                        FullWidthCheckEval(*ctx.evaluator, num_vars, **pm, ctx.bitwidth);
                    fw_ok       = check.passed;
                    fw_verified = check.passed;
                }
                if (fw_ok) {
                    ItemMetadata meta;
                    meta.sig_vector   = sig;
                    meta.verification = fw_verified ? VerificationState::kVerified
                                                    : VerificationState::kUnverified;

                    return Ok(
                        std::optional< OrchestratorResult >(OrchestratorResult{
                            .outcome =
                                PassOutcome::Success(std::move(*pm), {}, meta.verification),
                            .metadata     = std::move(meta),
                            .run_metadata = ctx.run_metadata,
                        })
                    );
                }
            }

            // Eliminate auxiliary variables
            auto elim                 = EliminateAuxVars(sig, vars);
            const auto real_var_count = static_cast< uint32_t >(elim.real_vars.size());

            if (real_var_count > ctx.opts.max_vars) {
                return Err< std::optional< OrchestratorResult > >(
                    CobraError::kTooManyVariables,
                    "Variable count after elimination (" + std::to_string(real_var_count)
                        + ") exceeds max_vars (" + std::to_string(ctx.opts.max_vars) + ")"
                );
            }

            auto original_indices = BuildVarSupport(vars, elim.real_vars);

            // Mirror RunBuildSignatureState: when an evaluator is
            // available, downstream candidates MUST be lifted back to
            // the original variable space and re-checked there
            // (VerifyInOriginalSpace). Hardcoding this flag to false
            // bypassed verification entirely on the no-AST seed path:
            // a Dirac signature (zero on {0,1}^n, nonzero at full
            // width) would round-trip as a verified Constant(0)
            // because the boolean-domain AuxVarEliminator collapses
            // real_vars to empty, the remapped evaluator pins all
            // dropped vars to 0 (where the Dirac function also
            // evaluates to 0), and the orchestrator accepted the
            // candidate without consulting the original evaluator.
            bool needs_verification = ctx.evaluator.has_value();

            WorkItem sig_seed;
            sig_seed.payload = SignatureStatePayload{
                .ctx = {
                    .sig                               = sig,
                    .real_vars                         = elim.real_vars,
                    .elimination                       = std::move(elim),
                    .original_indices                  = std::move(original_indices),
                    .needs_original_space_verification = needs_verification,
                },
            };
            sig_seed.features.provenance = Provenance::kOriginal;

            if (auto fast_path = TryReducedPolynomialSeedOutcome(sig_seed, ctx)) {
                return Ok(std::optional< OrchestratorResult >(std::move(*fast_path)));
            }

            auto group_id = CreateGroup(ctx.competition_groups, ctx.next_group_id);

            auto sig_item     = std::move(sig_seed);
            sig_item.group_id = group_id;
            worklist.Push(std::move(sig_item));

            return Ok(std::optional< OrchestratorResult >(std::nullopt));
        }

        // Seed the worklist for the with-AST path.
        Result< std::optional< OrchestratorResult > >
        SeedWithAst(const Expr &input_expr, OrchestratorContext &ctx, Worklist &worklist) {
            // Create initial AST item, folding constant bitwise subtrees and
            // pre-simplifying small subexpressions via pattern-table lookup.
            // This peels off MBA obfuscation layers (e.g., (X+Y+1)+(~X|~Y) -> X|Y)
            // before classification.
            auto rewritten_ast = SimplifyPatternSubtrees(CloneExpr(input_expr), ctx.bitwidth);
            WorkItem seed;
            seed.payload = AstPayload{
                .expr       = std::move(rewritten_ast),
                .provenance = Provenance::kOriginal,
            };
            seed.features.provenance = Provenance::kOriginal;

            // Prerequisite: lower NOT-over-arith
            auto lower_result = RunLowerNotOverArith(seed, ctx);
            if (!lower_result.has_value()) {
                return std::unexpected(lower_result.error());
            }

            auto &lr = lower_result.value();

            WorkItem *classify_target = nullptr;
            std::optional< WorkItem > lowered_item;

            if (lr.decision == PassDecision::kAdvance && !lr.next.empty()) {
                lowered_item       = std::move(lr.next[0]);
                classify_target    = &*lowered_item;
                ctx.lowering_fired = true;
            } else {
                classify_target = &seed;
            }

            // Classify the target
            auto cls_result = RunClassifyAst(*classify_target, ctx);
            if (!cls_result.has_value()) {
                return std::unexpected(cls_result.error());
            }

            auto &cr        = cls_result.value();
            auto classified = std::move(cr.next[0]);
            auto cls        = classified.features.classification;

            // Copy classification to the original seed.
            seed.features.classification = cls;
            if (auto *ast = std::get_if< AstPayload >(&seed.payload)) {
                ast->classification = cls;
            }
            // Push items to the worklist.
            // Both branches ensure a kLowered item enters the worklist
            // so the scheduler routes it into kBuildSignatureState.
            if (lowered_item) {
                // Lowering fired: classified item is already kLowered.
                worklist.Push(std::move(classified));
                // Push the original for the semilinear path.
                worklist.Push(std::move(seed));
            } else {
                // Lowering was a no-op: promote to kLowered so the
                // scheduler treats it identically to the lowered case.
                if (auto *ast = std::get_if< AstPayload >(&classified.payload)) {
                    ast->provenance = Provenance::kLowered;
                }
                classified.features.provenance = Provenance::kLowered;
                worklist.Push(std::move(classified));
                // Push the original for semilinear if applicable.
                if (cls && cls->semantic == SemanticClass::kSemilinear) {
                    worklist.Push(std::move(seed));
                }
            }

            return Ok(std::optional< OrchestratorResult >(std::nullopt));
        }

        SimplifyOutcome ToSimplifyOutcome(
            OrchestratorResult result, const Expr *original_expr,
            const OrchestratorTelemetry &telemetry, uint32_t bitwidth,
            const std::optional< ExprCost > &input_cost
        ) {
            SimplifyOutcome outcome;

            if (result.outcome.Succeeded()) {
                outcome.real_vars = result.outcome.RealVars();
                // Read PassOutcome.Verification() instead of the parallel
                // ItemMetadata.verification field. The two were initialized
                // from the same source at every call site by convention; a
                // future producer that stamps PassOutcome correctly but
                // forgets the metadata field would otherwise see its
                // verified rewrite reported as unverified. PassOutcome is
                // the authoritative source for the success branch.
                outcome.verified =
                    result.outcome.Verification() == VerificationState::kVerified;
                outcome.expr       = CleanupFinalExpr(result.outcome.TakeExpr(), bitwidth);
                outcome.sig_vector = std::move(result.metadata.sig_vector);
                outcome.kind       = SimplifyOutcome::Kind::kSimplified;

                // Don't return a result that blows up relative to the input. A
                // CoB-linear function (e.g. sum(xi) - xor(xi)) recovers an
                // exponential AND-basis expansion that is correct but far larger
                // than the already-minimal input; keep the input in that case.
                // See IsCostBlowup for the ratio/floor rationale.
                if (original_expr != nullptr && input_cost.has_value()) {
                    const auto out_cost = ComputeCost(*outcome.expr).cost;
                    if (IsCostBlowup(out_cost, *input_cost)) {
                        outcome.kind = SimplifyOutcome::Kind::kUnchangedUnsupported;
                        outcome.expr = CloneExpr(*original_expr);
                        outcome.real_vars.clear();
                        outcome.verified = false;
                        // Stamp a structured reason so the unsupported result
                        // still satisfies the has_structured_reason invariant
                        // (set on result.metadata so the copy below propagates).
                        result.metadata.reason_code =
                            ReasonCode{ ReasonCategory::kCostRejected,
                                        ReasonDomain::kOrchestrator, 0 };
                    }
                }
            } else {
                outcome.kind = SimplifyOutcome::Kind::kUnchangedUnsupported;
                outcome.expr = original_expr != nullptr ? CloneExpr(*original_expr) : nullptr;
            }

            outcome.diag.classification = result.run_metadata.input_classification;
            outcome.diag.structural_transform_rounds =
                result.metadata.structural_transform_rounds;
            outcome.diag.transform_produced_candidate =
                result.metadata.transform_produced_candidate;
            outcome.diag.candidate_failed_verification =
                result.metadata.candidate_failed_verification;
            outcome.diag.reason_code = result.metadata.reason_code;
            outcome.diag.cause_chain = std::move(result.metadata.cause_chain);

            if (!result.outcome.Succeeded()) {
                outcome.diag.reason = result.outcome.Reason().top.message;
            }

            outcome.telemetry = {
                .total_expansions    = telemetry.total_expansions,
                .max_depth_reached   = telemetry.max_depth_reached,
                .candidates_verified = telemetry.candidates_verified,
                .queue_high_water    = telemetry.queue_high_water,
            };

            return outcome;
        }

    } // namespace

    // Upper bound on the number of input variables the orchestrator
    // will accept before any signature work runs. The sig pipeline is
    // O(2^vars.size()) in both time and space (kLen = 1 << num_vars
    // in EvaluateBooleanSignature, plus follow-on passes that walk
    // the sig), so an unbounded vars.size() is a DoS vector — a
    // caller can request 2^40 entries and OOM the process before any
    // max_vars policy check fires (those checks happen on the
    // post-AuxVarEliminator real_vars count, which presupposes the
    // sig has already been computed). 24 caps the sig at ~16M
    // entries (~128 MiB) which is well above the 6-8 vars used by
    // the existing test corpus, the 20-var kMaxPolyVars ceiling, and
    // the 16-var default opts.max_vars policy.
    inline constexpr uint32_t kMaxInputVars = 24;

    namespace {

        // The right shifts over bitwise atoms in `expr`, each replaced by a
        // fresh variable numbered from `first`, equal shifts sharing one. To
        // the solver such a shift is an atom like any other, but over the
        // Boolean points a shifted variable evaluates to nothing and takes the
        // identity written over it down with it; as a variable of its own it
        // is visible again. The proof afterwards is over the original, so
        // what the substitution loses is at most a rewrite, never soundness.
        bool AtomShiftEquivalent(const Expr &a, const Expr &b) {
            if (ExprStructurallyEqual(a, b)) { return true; }
            if (a.kind != Expr::Kind::kShr || b.kind != Expr::Kind::kShr
                || a.constant_val != b.constant_val || a.children.size() != 1
                || b.children.size() != 1)
            {
                return false;
            }
            const Expr &ac = *a.children[0];
            const Expr &bc = *b.children[0];
            if (ac.kind == bc.kind && ac.children.size() == 2 && bc.children.size() == 2
                && (ac.kind == Expr::Kind::kXor || ac.kind == Expr::Kind::kAnd
                    || ac.kind == Expr::Kind::kOr))
            {
                return ExprStructurallyEqual(*ac.children[0], *bc.children[1])
                    && ExprStructurallyEqual(*ac.children[1], *bc.children[0]);
            }
            return false;
        }

        std::unique_ptr< Expr > HideAtomShifts(
            const Expr &expr, uint32_t first, std::vector< std::unique_ptr< Expr > > &hidden
        ) {
            if (expr.kind == Expr::Kind::kShr && IsBitwiseAtom(*expr.children[0])) {
                for (size_t index = 0; index < hidden.size(); ++index) {
                    if (AtomShiftEquivalent(*hidden[index], expr)) {
                        return Expr::Variable(first + static_cast< uint32_t >(index));
                    }
                }
                hidden.push_back(CloneExpr(expr));
                return Expr::Variable(first + static_cast< uint32_t >(hidden.size() - 1));
            }
            auto copy          = std::make_unique< Expr >();
            copy->kind         = expr.kind;
            copy->constant_val = expr.constant_val;
            copy->var_index    = expr.var_index;
            for (const auto &child : expr.children) {
                copy->children.push_back(HideAtomShifts(*child, first, hidden));
            }
            return copy;
        }

        // `expr` with every variable numbered from `first` replaced by the
        // subtree it stands for - recursively, since a hidden subtree may
        // itself stand on earlier ones.
        std::unique_ptr< Expr > RevealHidden(
            const Expr &expr, uint32_t first, const std::vector< std::unique_ptr< Expr > > &hidden
        ) {
            if (expr.kind == Expr::Kind::kVariable && expr.var_index >= first) {
                return RevealHidden(*hidden[expr.var_index - first], first, hidden);
            }
            auto copy          = std::make_unique< Expr >();
            copy->kind         = expr.kind;
            copy->constant_val = expr.constant_val;
            copy->var_index    = expr.var_index;
            for (const auto &child : expr.children) {
                copy->children.push_back(RevealHidden(*child, first, hidden));
            }
            return copy;
        }

        // The variables `candidate` reads, in the original index space, and
        // the expression rewritten into the index space of just those - the
        // `real_vars` contract of an outcome.
        std::vector< std::string >
        CompressToSupport(Expr &candidate, const std::vector< std::string > &vars) {
            std::vector< uint32_t > used;
            CollectVariables(candidate, used);
            std::ranges::sort(used);
            used.erase(std::unique(used.begin(), used.end()), used.end());
            std::vector< uint32_t > compress(vars.size(), 0);
            std::vector< std::string > real_vars;
            for (size_t position = 0; position < used.size(); ++position) {
                compress[used[position]] = static_cast< uint32_t >(position);
                real_vars.push_back(vars[used[position]]);
            }
            RemapVarIndices(candidate, compress);
            return real_vars;
        }

        // `candidate`, in the index space of `real_vars`, as a verified outcome
        // when it agrees with `expr` on the bits of `mask` at full width.
        std::optional< SimplifyOutcome > VerifiedOnMask(
            const std::vector< std::string > &vars, const Expr &expr,
            std::unique_ptr< Expr > candidate, std::vector< std::string > real_vars, uint64_t mask,
            uint32_t bitwidth
        ) {
            CheckResult check{ .passed = false, .failing_input = {} };
            if (mask == Bitmask(bitwidth)) {
                auto eval = Evaluator::FromExpr(expr, bitwidth);
                check     = internal::VerifyInOriginalSpace(eval, vars, real_vars, *candidate, bitwidth);
            } else {
                auto masked_input = Expr::BitwiseAnd(CloneExpr(expr), Expr::Constant(mask));
                auto masked_candidate =
                    Expr::BitwiseAnd(CloneExpr(*candidate), Expr::Constant(mask));
                auto eval = Evaluator::FromExpr(*masked_input, bitwidth);
                check     = internal::VerifyInOriginalSpace(
                    eval, vars, real_vars, *masked_candidate, bitwidth
                );
            }
            if (!check.passed) { return std::nullopt; }

            SimplifyOutcome outcome;
            outcome.kind       = SimplifyOutcome::Kind::kSimplified;
            outcome.sig_vector = EvaluateBooleanSignature(
                *candidate, static_cast< uint32_t >(real_vars.size()), bitwidth
            );
            outcome.expr      = std::move(candidate);
            outcome.real_vars = std::move(real_vars);
            outcome.verified  = true;
            return outcome;
        }

        // Prune subterms that contribute zero to the low `width` bits (`low_mask`)
        // through ring/bitwise operations (e.g., `(x & 0xFFFFFFFF00000000)` or
        // `shl(x, 32)` under a 32-bit demanded mask). Never descends into `kShr`
        // or comparisons, which inspect bits above `width - 1`.
        size_t ExprNodeCount(const Expr &expr) {
            size_t n = 1;
            for (const auto &child : expr.children) {
                n += ExprNodeCount(*child);
            }
            return n;
        }

        struct KnownInfo
        {
            uint64_t known_zero     = 0;
            unsigned __int128 max_v = 0;
        };

        using KnownInfoCache = std::unordered_map< const Expr *, KnownInfo >;

        // Single-pass memoized conservative `(known_zero, max_unsigned_value)` at `bitwidth`.
        // Preserves exact sums like `(x & 0xFFFFFFFF) + 2 + (x & 1) <= 0x100000002`
        // without exponential re-traversal of unshared DAG-expanded `Expr` trees.
        KnownInfo ComputeKnownInfo(
            const Expr &expr, uint32_t bitwidth, KnownInfoCache &cache, unsigned depth = 0
        ) {
            const uint64_t full = Bitmask(bitwidth);
            if (depth > 32) {
                return KnownInfo{ .known_zero = 0, .max_v = full };
            }
            if (const auto it = cache.find(&expr); it != cache.end()) {
                return it->second;
            }
            const auto high_zeros_from_max = [&](unsigned __int128 mv) -> uint64_t {
                if (mv > static_cast< unsigned __int128 >(full)) {
                    return 0;
                }
                const uint64_t hi_mask = mv == 0
                    ? 0ULL
                    : Bitmask(static_cast< uint32_t >(
                          64 - std::countl_zero(static_cast< uint64_t >(mv))
                      ));
                return (~hi_mask) & full;
            };
            KnownInfo out{ .known_zero = 0, .max_v = full };
            switch (expr.kind) {
                case Expr::Kind::kConstant: {
                    const uint64_t cv = expr.constant_val & full;
                    out.known_zero    = (~cv) & full;
                    out.max_v         = cv;
                    break;
                }
                case Expr::Kind::kCmpEq:
                case Expr::Kind::kCmpUlt:
                case Expr::Kind::kCmpSlt:
                    out.known_zero = (~uint64_t{ 1 }) & full;
                    out.max_v      = 1;
                    break;
                case Expr::Kind::kAnd:
                    if (expr.children.size() == 2) {
                        const KnownInfo l = ComputeKnownInfo(*expr.children[0], bitwidth, cache, depth + 1);
                        const KnownInfo r = ComputeKnownInfo(*expr.children[1], bitwidth, cache, depth + 1);
                        out.known_zero    = (l.known_zero | r.known_zero) & full;
                        const unsigned __int128 kz_max = (~out.known_zero) & full;
                        out.max_v = std::min({ l.max_v, r.max_v, kz_max });
                    }
                    break;
                case Expr::Kind::kOr:
                case Expr::Kind::kXor:
                    if (expr.children.size() == 2) {
                        const KnownInfo l = ComputeKnownInfo(*expr.children[0], bitwidth, cache, depth + 1);
                        const KnownInfo r = ComputeKnownInfo(*expr.children[1], bitwidth, cache, depth + 1);
                        out.known_zero    = (l.known_zero & r.known_zero) & full;
                        out.max_v         = (~out.known_zero) & full;
                    }
                    break;
                case Expr::Kind::kShr:
                    if (expr.children.size() == 1) {
                        if (expr.constant_val >= bitwidth) {
                            out.known_zero = full;
                            out.max_v      = 0;
                        } else {
                            const KnownInfo c =
                                ComputeKnownInfo(*expr.children[0], bitwidth, cache, depth + 1);
                            const uint64_t high_zeros = expr.constant_val == 0
                                ? 0ULL
                                : (~Bitmask(bitwidth - static_cast< uint32_t >(expr.constant_val)));
                            out.max_v      = c.max_v >> expr.constant_val;
                            out.known_zero = ((c.known_zero >> expr.constant_val) | high_zeros
                                              | high_zeros_from_max(out.max_v))
                                & full;
                        }
                    }
                    break;
                case Expr::Kind::kMul:
                    if (expr.children.size() == 2) {
                        const KnownInfo l = ComputeKnownInfo(*expr.children[0], bitwidth, cache, depth + 1);
                        const KnownInfo r = ComputeKnownInfo(*expr.children[1], bitwidth, cache, depth + 1);
                        if (l.max_v == 0 || r.max_v == 0) {
                            out.known_zero = full;
                            out.max_v      = 0;
                            break;
                        }
                        if (l.max_v <= static_cast< unsigned __int128 >(full) / r.max_v) {
                            out.max_v = l.max_v * r.max_v;
                        } else {
                            out.max_v = full;
                        }
                        bool handled_const = false;
                        for (size_t side = 0; side < 2; ++side) {
                            if (expr.children[side]->kind == Expr::Kind::kConstant) {
                                const uint64_t cv = expr.children[side]->constant_val & full;
                                const uint32_t tz = static_cast< uint32_t >(std::countr_zero(cv));
                                if (std::has_single_bit(cv)) {
                                    const uint64_t cz = side == 0 ? r.known_zero : l.known_zero;
                                    out.known_zero    = ((cz << tz) | Bitmask(tz)) & full;
                                } else {
                                    out.known_zero = Bitmask(tz) & full;
                                }
                                handled_const = true;
                                break;
                            }
                        }
                        if (!handled_const) {
                            const uint64_t lnz = (~l.known_zero) & full;
                            const uint64_t rnz = (~r.known_zero) & full;
                            const uint32_t tz  = static_cast< uint32_t >(
                                std::countr_zero(lnz) + std::countr_zero(rnz)
                            );
                            out.known_zero = tz >= bitwidth ? full : Bitmask(tz);
                        }
                        out.known_zero |= high_zeros_from_max(out.max_v);
                        out.known_zero &= full;
                    }
                    break;
                case Expr::Kind::kAdd:
                    if (expr.children.size() == 2) {
                        const KnownInfo l = ComputeKnownInfo(*expr.children[0], bitwidth, cache, depth + 1);
                        const KnownInfo r = ComputeKnownInfo(*expr.children[1], bitwidth, cache, depth + 1);
                        const uint64_t lnz = (~l.known_zero) & full;
                        const uint64_t rnz = (~r.known_zero) & full;
                        if (lnz == 0) {
                            out = r;
                            break;
                        }
                        if (rnz == 0) {
                            out = l;
                            break;
                        }
                        const uint32_t tz = static_cast< uint32_t >(
                            std::min(std::countr_zero(lnz), std::countr_zero(rnz))
                        );
                        const unsigned __int128 sum = l.max_v + r.max_v;
                        out.max_v                   = sum <= static_cast< unsigned __int128 >(full) ? sum : full;
                        out.known_zero              = (Bitmask(tz) | high_zeros_from_max(sum)) & full;
                    }
                    break;
                case Expr::Kind::kNeg:
                    if (expr.children.size() == 1) {
                        const KnownInfo c = ComputeKnownInfo(*expr.children[0], bitwidth, cache, depth + 1);
                        const uint64_t nz = (~c.known_zero) & full;
                        if (nz == 0) {
                            out.known_zero = full;
                            out.max_v      = 0;
                        } else {
                            out.known_zero = Bitmask(static_cast< uint32_t >(std::countr_zero(nz)));
                            out.max_v      = (~out.known_zero) & full;
                        }
                    }
                    break;
                case Expr::Kind::kNot:
                    if (expr.children.size() == 1 && expr.children[0]->kind == Expr::Kind::kConstant) {
                        const uint64_t nv = (~expr.children[0]->constant_val) & full;
                        out.known_zero    = (~nv) & full;
                        out.max_v         = nv;
                    }
                    break;
                default:
                    break;
            }
            cache.emplace(&expr, out);
            return out;
        }

        // Conservative bitmask of bits provably 0 in `expr` at `bitwidth`.
        uint64_t ExprKnownZero(const Expr &expr, uint32_t bitwidth) {
            KnownInfoCache cache;
            return ComputeKnownInfo(expr, bitwidth, cache).known_zero;
        }

        // True when `expr` is already a trivial comparison/boolean form (`cmp`,
        // `cmp ^ 1`, `cmp | C`, `-cmp`, `-(cmp ^ 1)`) so demanded-bit pruning may
        // return it cleanly without preempting complex MBA cuts.
        bool IsMinimalComparisonForm(const Expr &expr) {
            if (IsComparison(expr.kind)) {
                return !ContainsComparison(*expr.children[0]) && !ContainsComparison(*expr.children[1]);
            }
            if (expr.kind == Expr::Kind::kNeg && expr.children.size() == 1) {
                return IsMinimalComparisonForm(*expr.children[0]);
            }
            if ((expr.kind == Expr::Kind::kXor || expr.kind == Expr::Kind::kOr
                 || expr.kind == Expr::Kind::kAdd)
                && expr.children.size() == 2)
            {
                if (expr.children[0]->kind == Expr::Kind::kConstant) {
                    return IsMinimalComparisonForm(*expr.children[1]);
                }
                if (expr.children[1]->kind == Expr::Kind::kConstant) {
                    return IsMinimalComparisonForm(*expr.children[0]);
                }
            }
            return false;
        }

        // Exact bit-slice decomposition of `(base >> shift) & mask` (`shift > 0`),
        // `(base << (-shift)) & mask` (`shift < 0`), or `base & mask` (`shift == 0`).
        // Returns nullopt if `e` does not have this shape.
        struct ShiftedMaskSlice
        {
            const Expr *base = nullptr;
            int32_t shift    = 0;
            uint64_t mask    = 0;
        };

        std::optional< ShiftedMaskSlice > MatchShiftedMaskSlice(const Expr &e, uint32_t bitwidth) {
            const uint64_t full = Bitmask(bitwidth);
            auto match_inner = [&](const Expr &inner, uint64_t m) -> std::optional< ShiftedMaskSlice > {
                if (inner.kind == Expr::Kind::kShr && inner.children.size() == 1
                    && inner.constant_val < bitwidth)
                {
                    const auto s = static_cast< int32_t >(inner.constant_val);
                    return ShiftedMaskSlice{ inner.children[0].get(), s,
                                             m & Bitmask(bitwidth - static_cast< uint32_t >(s)) };
                }
                if (inner.kind == Expr::Kind::kMul && inner.children.size() == 2) {
                    for (size_t ms = 0; ms < 2; ++ms) {
                        if (inner.children[ms]->kind == Expr::Kind::kConstant) {
                            const uint64_t cv = inner.children[ms]->constant_val & full;
                            if (cv > 1 && std::has_single_bit(cv)) {
                                const auto tz = static_cast< uint32_t >(std::countr_zero(cv));
                                if (tz < bitwidth) {
                                    return ShiftedMaskSlice{
                                        inner.children[1 - ms].get(), -static_cast< int32_t >(tz),
                                        m & ((~Bitmask(tz)) & full)
                                    };
                                }
                            }
                        }
                    }
                }
                return ShiftedMaskSlice{ &inner, 0, m };
            };
            if (e.kind == Expr::Kind::kAnd && e.children.size() == 2) {
                for (size_t side = 0; side < 2; ++side) {
                    if (e.children[side]->kind == Expr::Kind::kConstant) {
                        const uint64_t m = e.children[side]->constant_val & full;
                        return match_inner(*e.children[1 - side], m);
                    }
                }
            }
            if (e.kind == Expr::Kind::kShr && e.children.size() == 1 && e.constant_val < bitwidth) {
                return match_inner(e, full);
            }
            if (e.kind == Expr::Kind::kMul && e.children.size() == 2) {
                auto res = match_inner(e, full);
                if (res && res->shift < 0) {
                    return res;
                }
            }
            return std::nullopt;
        }

        std::unique_ptr< Expr > BuildShiftedMaskSlice(
            const Expr &base, int32_t shift, uint64_t mask, uint64_t demanded, uint32_t bitwidth
        ) {
            const uint64_t full = Bitmask(bitwidth);
            auto base_clone     = CloneExpr(base);
            std::unique_ptr< Expr > shifted;
            if (shift == 0) {
                shifted = std::move(base_clone);
            } else if (shift > 0) {
                shifted = Expr::LogicalShr(std::move(base_clone), static_cast< uint32_t >(shift));
            } else {
                shifted = Expr::Mul(
                    std::move(base_clone),
                    Expr::Constant(uint64_t{ 1 } << static_cast< uint32_t >(-shift))
                );
            }
            if ((mask & demanded) == demanded) {
                return shifted;
            }
            return Expr::BitwiseAnd(std::move(shifted), Expr::Constant(mask & full));
        }

        // Prune subterms that contribute zero to `demanded` (arbitrary bitmask) through
        // bitwise and ring operations, and normalize exact shifted-mask slices
        // (`((x >> a) & M) << b == (x >> (a - b)) & ((M & Bitmask(bw - a)) << b)` for `a >= b`,
        // `(x & M) >> a == (x >> a) & (M >> a)`, and merging `kOr` terms over the same
        // `(base, shift)`). For carrying arithmetic (`kAdd`, `kNeg`, non-pow2 `kMul`),
        // conservatively demands every bit below the highest demanded bit.
        //
        // `meaningful_prune` is set ONLY when a non-constant subexpression is genuinely
        // annihilated by bit demand, two shifted-mask slices merge, or a non-constant
        // shift/mask slice collapses — NEVER for trivial constant-identity cleanup such as
        // `0 ^ X -> X` or `0 + X -> X` emitted by `select(c, A, 0)` / `sub 0, X` lowering.
        std::unique_ptr< Expr > PruneUndemandedBits(
            const Expr &expr, uint64_t demanded, uint32_t bitwidth, bool &changed,
            bool &meaningful_prune, unsigned depth = 0
        ) {
            const uint64_t full = Bitmask(bitwidth);
            demanded &= full;
            if (demanded == 0) {
                if (expr.kind != Expr::Kind::kConstant) {
                    changed          = true;
                    meaningful_prune = true;
                } else if (expr.constant_val != 0) {
                    changed = true;
                }
                return Expr::Constant(0);
            }
            if (depth > 32) {
                return CloneExpr(expr);
            }
            if ((ExprKnownZero(expr, bitwidth) & demanded) == demanded) {
                if (expr.kind != Expr::Kind::kConstant) {
                    changed          = true;
                    meaningful_prune = true;
                } else if ((expr.constant_val & demanded) != 0) {
                    changed = true;
                }
                return Expr::Constant(0);
            }
            const uint32_t low_width = DemandedWidth(demanded, bitwidth);
            const uint64_t carry_mask = low_width == 0 ? 0ULL : Bitmask(low_width);
            auto is_zero_on = [&](const Expr &e, uint64_t mask) {
                return (e.kind == Expr::Kind::kConstant && (e.constant_val & mask) == 0)
                    || ((ExprKnownZero(e, bitwidth) & mask) == mask);
            };

            switch (expr.kind) {
                case Expr::Kind::kAnd: {
                    if (expr.children.size() == 2) {
                        for (size_t side = 0; side < 2; ++side) {
                            if (expr.children[side]->kind == Expr::Kind::kConstant) {
                                const uint64_t cv       = expr.children[side]->constant_val & full;
                                const uint64_t next_dem = demanded & cv;
                                if (next_dem == 0) {
                                    changed = true;
                                    if (expr.children[1 - side]->kind != Expr::Kind::kConstant) {
                                        meaningful_prune = true;
                                    }
                                    return Expr::Constant(0);
                                }
                                auto other = PruneUndemandedBits(
                                    *expr.children[1 - side], next_dem, bitwidth, changed, meaningful_prune, depth + 1
                                );
                                if (is_zero_on(*other, next_dem)) {
                                    changed = true;
                                    if (expr.children[1 - side]->kind != Expr::Kind::kConstant) {
                                        meaningful_prune = true;
                                    }
                                    return Expr::Constant(0);
                                }
                                if (other->kind == Expr::Kind::kConstant) {
                                    changed = true;
                                    return Expr::Constant((other->constant_val & cv) & full);
                                }
                                // Drop a mask that covers every demanded bit.
                                if (next_dem == demanded) {
                                    changed = true;
                                    if (cv != full) {
                                        meaningful_prune = true;
                                    }
                                    return other;
                                }
                                // Collapse nested constant masks `(x & c1) & c2`.
                                if (other->kind == Expr::Kind::kAnd && other->children.size() == 2) {
                                    for (size_t s2 = 0; s2 < 2; ++s2) {
                                        if (other->children[s2]->kind == Expr::Kind::kConstant) {
                                            const uint64_t inner_c = other->children[s2]->constant_val & full;
                                            const uint64_t merged  = cv & inner_c & full;
                                            changed = true;
                                            if ((merged & demanded) == 0) {
                                                if (other->children[1 - s2]->kind != Expr::Kind::kConstant) {
                                                    meaningful_prune = true;
                                                }
                                                return Expr::Constant(0);
                                            }
                                            // If `cv` clears ONLY undemanded bits relative to `inner_c`,
                                            // keep `inner_c` so `IRReconstructor` can elide known-zero masks.
                                            const uint64_t keep_c =
                                                ((inner_c & demanded) == (merged & demanded)) ? inner_c : merged;
                                            return Expr::BitwiseAnd(
                                                std::move(other->children[1 - s2]),
                                                Expr::Constant(keep_c)
                                            );
                                        }
                                    }
                                }
                                // If `other` is already known zero outside `cv` on `demanded`, drop `& cv`.
                                const uint64_t other_kz = ExprKnownZero(*other, bitwidth);
                                if (((~other_kz) & (demanded & ~cv)) == 0) {
                                    changed = true;
                                    return other;
                                }
                                // Shrink `cv` by bits of `other` already proved zero (e.g.
                                // `((x & 0xFFFFFFFF) + 2 + (x & 1)) >> 1 & 0x100000001 -> & 1`).
                                const uint64_t eff_cv = cv & (~other_kz & full);
                                if (eff_cv != cv) {
                                    changed          = true;
                                    meaningful_prune = true;
                                    if ((eff_cv & demanded) == 0) {
                                        return Expr::Constant(0);
                                    }
                                    if ((eff_cv & demanded) == demanded && ((~other_kz) & (demanded & ~eff_cv)) == 0) {
                                        return other;
                                    }
                                    return Expr::BitwiseAnd(std::move(other), Expr::Constant(eff_cv));
                                }
                                return Expr::BitwiseAnd(std::move(other), Expr::Constant(cv));
                            }
                        }
                        auto l = PruneUndemandedBits(*expr.children[0], demanded, bitwidth, changed, meaningful_prune, depth + 1);
                        auto r = PruneUndemandedBits(*expr.children[1], demanded, bitwidth, changed, meaningful_prune, depth + 1);
                        if (is_zero_on(*l, demanded) || is_zero_on(*r, demanded)) {
                            changed = true;
                            if ((is_zero_on(*l, demanded) && expr.children[0]->kind != Expr::Kind::kConstant)
                                || (is_zero_on(*r, demanded) && expr.children[1]->kind != Expr::Kind::kConstant))
                            {
                                meaningful_prune = true;
                            }
                            return Expr::Constant(0);
                        }
                        if (l->kind == Expr::Kind::kConstant
                            && (l->constant_val & demanded) == demanded)
                        {
                            changed = true;
                            return r;
                        }
                        if (r->kind == Expr::Kind::kConstant
                            && (r->constant_val & demanded) == demanded)
                        {
                            changed = true;
                            return l;
                        }
                        if (l->kind == Expr::Kind::kConstant && r->kind == Expr::Kind::kConstant) {
                            changed = true;
                            return Expr::Constant((l->constant_val & r->constant_val) & full);
                        }
                        return Expr::BitwiseAnd(std::move(l), std::move(r));
                    }
                    break;
                }
                case Expr::Kind::kOr: {
                    if (expr.children.size() == 2) {
                        // Flatten nested `kOr` trees so disjoint shifted-mask slices over
                        // the same `(base, shift)` combine regardless of parenthesization.
                        std::vector< const Expr * > raw_terms;
                        auto collect_or = [&](auto &self, const Expr &node) -> void {
                            if (node.kind == Expr::Kind::kOr && node.children.size() == 2) {
                                self(self, *node.children[0]);
                                self(self, *node.children[1]);
                            } else {
                                raw_terms.push_back(&node);
                            }
                        };
                        collect_or(collect_or, expr);

                        std::vector< std::unique_ptr< Expr > > terms;
                        terms.reserve(raw_terms.size());
                        uint64_t const_acc = 0;
                        bool had_const     = false;
                        for (const Expr *raw : raw_terms) {
                            auto p = PruneUndemandedBits(*raw, demanded, bitwidth, changed, meaningful_prune, depth + 1);
                            if (is_zero_on(*p, demanded)) {
                                changed = true;
                                if (raw->kind != Expr::Kind::kConstant) {
                                    meaningful_prune = true;
                                }
                                continue;
                            }
                            if (p->kind == Expr::Kind::kConstant) {
                                const_acc |= p->constant_val & full;
                                if (had_const) {
                                    changed = true;
                                }
                                had_const = true;
                                continue;
                            }
                            terms.push_back(std::move(p));
                        }
                        if ((const_acc & demanded) == demanded) {
                            changed = true;
                            if (!terms.empty()) {
                                meaningful_prune = true;
                            }
                            return Expr::Constant(const_acc & full);
                        }
                        // Deduplicate identical OR terms (`A | A == A`).
                        for (size_t i = 0; i < terms.size(); ++i) {
                            for (size_t j = i + 1; j < terms.size();) {
                                if (ExprStructurallyEqual(*terms[i], *terms[j])) {
                                    terms.erase(terms.begin() + static_cast< ptrdiff_t >(j));
                                    changed          = true;
                                    meaningful_prune = true;
                                } else {
                                    ++j;
                                }
                            }
                        }
                        // Boolean absorption: `(A & B) | B == B` (across flattened AND factors).
                        auto has_and_factor = [](const auto &self, const Expr &node,
                                                 const Expr &target) -> bool {
                            if (ExprStructurallyEqual(node, target)) {
                                return true;
                            }
                            if (node.kind == Expr::Kind::kAnd && node.children.size() == 2) {
                                return self(self, *node.children[0], target)
                                    || self(self, *node.children[1], target);
                            }
                            return false;
                        };
                        for (size_t j = 0; j < terms.size();) {
                            bool absorbed = false;
                            if (terms[j]->kind == Expr::Kind::kAnd) {
                                for (size_t i = 0; i < terms.size(); ++i) {
                                    if (i != j
                                        && has_and_factor(has_and_factor, *terms[j], *terms[i]))
                                    {
                                        absorbed = true;
                                        break;
                                    }
                                }
                            }
                            if (absorbed) {
                                terms.erase(terms.begin() + static_cast< ptrdiff_t >(j));
                                changed          = true;
                                meaningful_prune = true;
                            } else {
                                ++j;
                            }
                        }
                        // Merge shifted-mask slices sharing `(base, shift)`:
                        // `((x >> s) & M1) | ((x >> s) & M2) == (x >> s) & (M1 | M2)`.
                        for (size_t i = 0; i < terms.size(); ++i) {
                            auto si = MatchShiftedMaskSlice(*terms[i], bitwidth);
                            if (!si) {
                                continue;
                            }
                            uint64_t combined_mask = si->mask;
                            bool merged_any        = false;
                            for (size_t j = i + 1; j < terms.size();) {
                                auto sj = MatchShiftedMaskSlice(*terms[j], bitwidth);
                                if (sj && sj->shift == si->shift
                                    && ExprStructurallyEqual(*sj->base, *si->base))
                                {
                                    combined_mask |= sj->mask;
                                    terms.erase(terms.begin() + static_cast< ptrdiff_t >(j));
                                    merged_any       = true;
                                    meaningful_prune = true;
                                    changed          = true;
                                } else {
                                    ++j;
                                }
                            }
                            if (merged_any) {
                                terms[i] = BuildShiftedMaskSlice(
                                    *si->base, si->shift, combined_mask, demanded, bitwidth
                                );
                            }
                        }
                        if (had_const && (const_acc & demanded) != 0) {
                            terms.push_back(Expr::Constant(const_acc & full));
                        }
                        if (terms.empty()) {
                            changed = true;
                            return Expr::Constant(0);
                        }
                        // Tentatively distribute `((X | Y) & C)` inside `kOr` when
                        // distributing allows masks to drop (via `ExprKnownZero`) or
                        // shifted-mask slices to merge with outer `kOr` siblings,
                        // committing ONLY if total node count strictly shrinks.
                        if (depth < 24 && !terms.empty()) {
                            bool has_masked_or = false;
                            for (const auto &t : terms) {
                                if (t->kind == Expr::Kind::kAnd && t->children.size() == 2) {
                                    for (size_t s = 0; s < 2; ++s) {
                                        if (t->children[s]->kind == Expr::Kind::kConstant
                                            && t->children[1 - s]->kind == Expr::Kind::kOr)
                                        {
                                            has_masked_or = true;
                                            break;
                                        }
                                    }
                                    if (has_masked_or) { break; }
                                }
                            }
                            if (has_masked_or) {
                                size_t cur_nodes = terms.size() > 0 ? terms.size() - 1 : 0;
                                for (const auto &t : terms) { cur_nodes += ExprNodeCount(*t); }
                                std::unique_ptr< Expr > dist_or;
                                auto append_or = [&](std::unique_ptr< Expr > piece) {
                                    dist_or = dist_or
                                        ? Expr::BitwiseOr(std::move(dist_or), std::move(piece))
                                        : std::move(piece);
                                };
                                for (const auto &t : terms) {
                                    bool distributed = false;
                                    if (t->kind == Expr::Kind::kAnd && t->children.size() == 2) {
                                        for (size_t s = 0; s < 2; ++s) {
                                            if (t->children[s]->kind == Expr::Kind::kConstant
                                                && t->children[1 - s]->kind == Expr::Kind::kOr)
                                            {
                                                const uint64_t cv = t->children[s]->constant_val & full;
                                                // Avoid duplicating large nested OR trees.
                                                std::vector< const Expr * > sub_or;
                                                auto collect_sub = [&](auto &self, const Expr &n) -> void {
                                                    if (n.kind == Expr::Kind::kOr && n.children.size() == 2) {
                                                        self(self, *n.children[0]);
                                                        self(self, *n.children[1]);
                                                    } else {
                                                        sub_or.push_back(&n);
                                                    }
                                                };
                                                collect_sub(collect_sub, *t->children[1 - s]);
                                                if (sub_or.size() <= 8) {
                                                    for (const Expr *st : sub_or) {
                                                        append_or(Expr::BitwiseAnd(
                                                            CloneExpr(*st), Expr::Constant(cv)
                                                        ));
                                                    }
                                                    distributed = true;
                                                }
                                                break;
                                            }
                                        }
                                    }
                                    if (!distributed) {
                                        append_or(CloneExpr(*t));
                                    }
                                }
                                if (dist_or) {
                                    bool dist_changed    = false;
                                    bool dist_meaningful = false;
                                    auto dist_pruned = PruneUndemandedBits(
                                        *dist_or, demanded, bitwidth, dist_changed,
                                        dist_meaningful, depth + 2
                                    );
                                    if (dist_pruned && ExprNodeCount(*dist_pruned) < cur_nodes) {
                                        changed          = true;
                                        meaningful_prune = true;
                                        return dist_pruned;
                                    }
                                }
                            }
                        }
                        auto acc = std::move(terms[0]);
                        for (size_t i = 1; i < terms.size(); ++i) {
                            acc = Expr::BitwiseOr(std::move(acc), std::move(terms[i]));
                        }
                        return acc;
                    }
                    break;
                }
                case Expr::Kind::kXor: {
                    if (expr.children.size() == 2) {
                        auto l = PruneUndemandedBits(*expr.children[0], demanded, bitwidth, changed, meaningful_prune, depth + 1);
                        auto r = PruneUndemandedBits(*expr.children[1], demanded, bitwidth, changed, meaningful_prune, depth + 1);
                        if (is_zero_on(*l, demanded)) {
                            changed = true;
                            if (expr.children[0]->kind != Expr::Kind::kConstant) {
                                meaningful_prune = true;
                            }
                            return r;
                        }
                        if (is_zero_on(*r, demanded)) {
                            changed = true;
                            if (expr.children[1]->kind != Expr::Kind::kConstant) {
                                meaningful_prune = true;
                            }
                            return l;
                        }
                        if (l->kind == Expr::Kind::kConstant && r->kind == Expr::Kind::kConstant) {
                            changed = true;
                            return Expr::Constant((l->constant_val ^ r->constant_val) & full);
                        }
                        if (ExprStructurallyEqual(*l, *r)) {
                            changed          = true;
                            meaningful_prune = true;
                            return Expr::Constant(0);
                        }
                        // Flatten nested `kXor` to cancel structurally identical terms
                        // (`(A ^ B) ^ A == B`, `(A ^ B) ^ (B ^ C) == A ^ C`).
                        if (l->kind == Expr::Kind::kXor || r->kind == Expr::Kind::kXor) {
                            std::vector< const Expr * > xterms;
                            auto collect_xor = [&](auto &self, const Expr &n) -> void {
                                if (n.kind == Expr::Kind::kXor && n.children.size() == 2) {
                                    self(self, *n.children[0]);
                                    self(self, *n.children[1]);
                                } else {
                                    xterms.push_back(&n);
                                }
                            };
                            collect_xor(collect_xor, *l);
                            collect_xor(collect_xor, *r);
                            bool canceled = false;
                            for (size_t i = 0; i < xterms.size(); ++i) {
                                if (xterms[i] == nullptr) { continue; }
                                for (size_t j = i + 1; j < xterms.size(); ++j) {
                                    if (xterms[j] != nullptr
                                        && ExprStructurallyEqual(*xterms[i], *xterms[j]))
                                    {
                                        xterms[i] = nullptr;
                                        xterms[j] = nullptr;
                                        canceled  = true;
                                        break;
                                    }
                                }
                            }
                            if (canceled) {
                                changed          = true;
                                meaningful_prune = true;
                                std::unique_ptr< Expr > acc;
                                for (const Expr *t : xterms) {
                                    if (t == nullptr) { continue; }
                                    acc = acc ? Expr::BitwiseXor(std::move(acc), CloneExpr(*t))
                                              : CloneExpr(*t);
                                }
                                return acc ? std::move(acc) : Expr::Constant(0);
                            }
                        }
                        // Exact single-bit adjacent-shift carry identity:
                        // For single demanded bit `1 << b` (`b + k + 1 < bitwidth`),
                        // `(((X + C1) >> (k + 1)) ^ ((X + C2) >> k))` at bit `b` when
                        // `(C1 & Bitmask(b + k)) == (C2 & Bitmask(b + k))` equals
                        // `((X + C1 ± (1 << (b + k))) >> (k + 1))` at bit `b`
                        // (`+` when bit `b + k` of `C1` and `C2` agree, `-` when they differ).
                        if (std::has_single_bit(demanded) && l->kind == Expr::Kind::kShr
                            && r->kind == Expr::Kind::kShr && l->children.size() == 1
                            && r->children.size() == 1)
                        {
                            const uint64_t k1 = l->constant_val;
                            const uint64_t k2 = r->constant_val;
                            if (k1 + 1 == k2 || k2 + 1 == k1) {
                                const uint32_t b = static_cast< uint32_t >(std::countr_zero(demanded));
                                const uint64_t k = std::min(k1, k2);
                                if (b + k + 1 < bitwidth) {
                                    const Expr &hi_arg = (k1 > k2) ? *l->children[0] : *r->children[0];
                                    const Expr &lo_arg = (k1 > k2) ? *r->children[0] : *l->children[0];
                                    auto split_add_const = [&](const Expr &e)
                                        -> std::pair< const Expr *, uint64_t > {
                                        if (e.kind == Expr::Kind::kAdd && e.children.size() == 2) {
                                            if (e.children[1]->kind == Expr::Kind::kConstant) {
                                                return { e.children[0].get(),
                                                         e.children[1]->constant_val & full };
                                            }
                                            if (e.children[0]->kind == Expr::Kind::kConstant) {
                                                return { e.children[1].get(),
                                                         e.children[0]->constant_val & full };
                                            }
                                        }
                                        return { &e, 0ULL };
                                    };
                                    const auto [hi_base, c1] = split_add_const(hi_arg);
                                    const auto [lo_base, c2] = split_add_const(lo_arg);
                                    const uint32_t bk        = static_cast< uint32_t >(b + k);
                                    const uint64_t low_bk    = bk == 0 ? 0ULL : Bitmask(bk);
                                    const uint64_t bit_bk    = uint64_t{ 1 } << bk;
                                    const bool same_exact    = ExprStructurallyEqual(hi_arg, lo_arg);
                                    const bool same_base     = same_exact
                                        || (ExprStructurallyEqual(*hi_base, *lo_base)
                                            && (c1 & low_bk) == (c2 & low_bk));
                                    if (same_base) {
                                        const bool same_bit =
                                            same_exact || (((c1 ^ c2) & bit_bk) == 0);
                                        const uint64_t delta =
                                            same_bit ? bit_bk : ((0ULL - bit_bk) & full);
                                        const Expr *base_ptr = same_exact ? hi_base : hi_base;
                                        const uint64_t nc    = (c1 + delta) & full;
                                        std::unique_ptr< Expr > shifted_sum = (nc == 0)
                                            ? CloneExpr(*base_ptr)
                                            : Expr::Add(CloneExpr(*base_ptr), Expr::Constant(nc));
                                        changed          = true;
                                        meaningful_prune = true;
                                        return Expr::LogicalShr(std::move(shifted_sum), k + 1);
                                    }
                                }
                            }
                        }
                        // Fold `(A ^ K1) ^ K2 -> A ^ (K1 ^ K2)` and
                        // `((A ^ K1) & M) ^ K2 -> (A & M) ^ ((K1 & M) ^ K2)`.
                        auto fold_xor_const = [&](std::unique_ptr< Expr > &var_side,
                                                  uint64_t k2) -> std::unique_ptr< Expr > {
                            if (var_side->kind == Expr::Kind::kXor && var_side->children.size() == 2) {
                                for (size_t s = 0; s < 2; ++s) {
                                    if (var_side->children[s]->kind == Expr::Kind::kConstant) {
                                        const uint64_t comb = (var_side->children[s]->constant_val ^ k2) & full;
                                        changed             = true;
                                        meaningful_prune    = true;
                                        auto inner          = std::move(var_side->children[1 - s]);
                                        if ((comb & demanded) == 0) {
                                            return inner;
                                        }
                                        return Expr::BitwiseXor(std::move(inner), Expr::Constant(comb));
                                    }
                                }
                            }
                            if (var_side->kind == Expr::Kind::kAnd && var_side->children.size() == 2) {
                                for (size_t ms = 0; ms < 2; ++ms) {
                                    if (var_side->children[ms]->kind == Expr::Kind::kConstant) {
                                        const uint64_t m = var_side->children[ms]->constant_val & full;
                                        auto &inner_op   = var_side->children[1 - ms];
                                        if (inner_op->kind == Expr::Kind::kXor && inner_op->children.size() == 2) {
                                            for (size_t xs = 0; xs < 2; ++xs) {
                                                if (inner_op->children[xs]->kind == Expr::Kind::kConstant) {
                                                    const uint64_t k1   = inner_op->children[xs]->constant_val & full;
                                                    const uint64_t comb = ((k1 & m) ^ k2) & full;
                                                    changed             = true;
                                                    meaningful_prune    = true;
                                                    auto masked = Expr::BitwiseAnd(
                                                        std::move(inner_op->children[1 - xs]), Expr::Constant(m)
                                                    );
                                                    if ((comb & demanded) == 0) {
                                                        return masked;
                                                    }
                                                    return Expr::BitwiseXor(
                                                        std::move(masked), Expr::Constant(comb)
                                                    );
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            return nullptr;
                        };
                        // When every demanded bit of a XOR constant is 1, `X ^ K == ~X`
                        // on `demanded`. For `c - inner`, `~(c - inner) == inner + (~c)`
                        // identically at all widths, eliminating both `kXor` and `kNeg`.
                        auto try_fold_not_sub = [&](std::unique_ptr< Expr > &var_side,
                                                    uint64_t k_val) -> std::unique_ptr< Expr > {
                            if ((k_val & demanded) != demanded) { return nullptr; }
                            if (var_side->kind == Expr::Kind::kAdd
                                && var_side->children.size() == 2)
                            {
                                for (size_t s = 0; s < 2; ++s) {
                                    if (var_side->children[s]->kind == Expr::Kind::kConstant
                                        && var_side->children[1 - s]->kind == Expr::Kind::kNeg
                                        && var_side->children[1 - s]->children.size() == 1)
                                    {
                                        const uint64_t c_val =
                                            var_side->children[s]->constant_val & full;
                                        const uint64_t nc = (~c_val) & full;
                                        changed           = true;
                                        meaningful_prune  = true;
                                        auto inner =
                                            std::move(var_side->children[1 - s]->children[0]);
                                        return nc == 0
                                            ? std::move(inner)
                                            : Expr::Add(std::move(inner), Expr::Constant(nc));
                                    }
                                }
                            }
                            return nullptr;
                        };
                        if (r->kind == Expr::Kind::kConstant) {
                            const uint64_t rv = r->constant_val & demanded;
                            if (auto folded = fold_xor_const(l, rv)) {
                                if (folded->kind == Expr::Kind::kXor && folded->children.size() == 2
                                    && folded->children[1]->kind == Expr::Kind::kConstant)
                                {
                                    if (auto ns = try_fold_not_sub(
                                            folded->children[0], folded->children[1]->constant_val
                                        ))
                                    {
                                        return ns;
                                    }
                                }
                                return folded;
                            }
                            if (auto ns = try_fold_not_sub(l, rv)) {
                                return ns;
                            }
                            if (rv != (r->constant_val & full)) {
                                changed = true;
                                return Expr::BitwiseXor(std::move(l), Expr::Constant(rv));
                            }
                        } else if (l->kind == Expr::Kind::kConstant) {
                            const uint64_t lv = l->constant_val & demanded;
                            if (auto folded = fold_xor_const(r, lv)) {
                                if (folded->kind == Expr::Kind::kXor && folded->children.size() == 2
                                    && folded->children[1]->kind == Expr::Kind::kConstant)
                                {
                                    if (auto ns = try_fold_not_sub(
                                            folded->children[0], folded->children[1]->constant_val
                                        ))
                                    {
                                        return ns;
                                    }
                                }
                                return folded;
                            }
                            if (auto ns = try_fold_not_sub(r, lv)) {
                                return ns;
                            }
                            if (lv != (l->constant_val & full)) {
                                changed = true;
                                return Expr::BitwiseXor(Expr::Constant(lv), std::move(r));
                            }
                        }
                        return Expr::BitwiseXor(std::move(l), std::move(r));
                    }
                    break;
                }
                case Expr::Kind::kShr: {
                    if (expr.children.size() == 1) {
                        if (expr.constant_val >= bitwidth) {
                            changed = true;
                            if (expr.children[0]->kind != Expr::Kind::kConstant) {
                                meaningful_prune = true;
                            }
                            return Expr::Constant(0);
                        }
                        const uint32_t s        = static_cast< uint32_t >(expr.constant_val);
                        const uint64_t child_dem = (demanded << s) & full;
                        if (child_dem == 0) {
                            changed = true;
                            if (expr.children[0]->kind != Expr::Kind::kConstant) {
                                meaningful_prune = true;
                            }
                            return Expr::Constant(0);
                        }
                        auto c = PruneUndemandedBits(*expr.children[0], child_dem, bitwidth, changed, meaningful_prune, depth + 1);
                        if (c->kind == Expr::Kind::kConstant) {
                            changed = true;
                            return Expr::Constant((c->constant_val & full) >> s);
                        }
                        if (s == 0) {
                            changed = true;
                            return c;
                        }
                        const auto fold_shr = [&](auto &self, std::unique_ptr< Expr > node, uint32_t shift,
                                                  uint64_t out_dem) -> std::unique_ptr< Expr > {
                            if (shift == 0) {
                                return node;
                            }
                            if (shift >= bitwidth) {
                                changed          = true;
                                meaningful_prune = true;
                                return Expr::Constant(0);
                            }
                            if (node->kind == Expr::Kind::kConstant) {
                                changed = true;
                                return Expr::Constant((node->constant_val & full) >> shift);
                            }
                            // `((-b) >> shift) & 1 == b` for any provably `{0, 1}` expression `b`.
                            if (out_dem == 1 && node->kind == Expr::Kind::kNeg && node->children.size() == 1) {
                                const uint64_t bkz = ExprKnownZero(*node->children[0], bitwidth);
                                if ((bkz & (full & ~uint64_t{ 1 })) == (full & ~uint64_t{ 1 })) {
                                    changed          = true;
                                    meaningful_prune = true;
                                    return std::move(node->children[0]);
                                }
                            }
                            // Exact branchless MSB zero-test:
                            // `((-Y * 2^k) >>u (W - 1)) == (Y != 0)` whenever the top `k + 1`
                            // bits of `Y` are provably zero (so `0 <= Y * 2^k < 2^(W-1)` and
                            // `Y * 2^k == 0` iff `Y == 0`).
                            if (shift == bitwidth - 1 && bitwidth >= 2) {
                                const auto try_zero_test = [&](std::unique_ptr< Expr > &y_node,
                                                               uint32_t k_sh) -> std::unique_ptr< Expr > {
                                    if (k_sh + 1 >= bitwidth || y_node->kind == Expr::Kind::kConstant) {
                                        return nullptr;
                                    }
                                    const uint64_t need_zero =
                                        (~Bitmask(bitwidth - 1 - k_sh)) & full;
                                    if ((ExprKnownZero(*y_node, bitwidth) & need_zero) == need_zero) {
                                        changed          = true;
                                        meaningful_prune = true;
                                        return Expr::BitwiseXor(
                                            Expr::CmpEq(std::move(y_node), Expr::Constant(0)),
                                            Expr::Constant(1)
                                        );
                                    }
                                    return nullptr;
                                };
                                if (node->kind == Expr::Kind::kNeg && node->children.size() == 1) {
                                    auto &inner = node->children[0];
                                    if (inner->kind == Expr::Kind::kMul && inner->children.size() == 2) {
                                        for (size_t ms = 0; ms < 2; ++ms) {
                                            if (inner->children[ms]->kind == Expr::Kind::kConstant) {
                                                const uint64_t cv = inner->children[ms]->constant_val & full;
                                                if (cv != 0 && std::has_single_bit(cv)) {
                                                    const uint32_t k_sh =
                                                        static_cast< uint32_t >(std::countr_zero(cv));
                                                    if (auto zt = try_zero_test(inner->children[1 - ms], k_sh)) {
                                                        return zt;
                                                    }
                                                }
                                            }
                                        }
                                    }
                                    if (auto zt = try_zero_test(inner, 0)) {
                                        return zt;
                                    }
                                } else if (node->kind == Expr::Kind::kMul && node->children.size() == 2) {
                                    for (size_t ms = 0; ms < 2; ++ms) {
                                        if (node->children[ms]->kind == Expr::Kind::kConstant) {
                                            const uint64_t neg_cv =
                                                (0ULL - node->children[ms]->constant_val) & full;
                                            if (neg_cv != 0 && std::has_single_bit(neg_cv)) {
                                                const uint32_t k_sh =
                                                    static_cast< uint32_t >(std::countr_zero(neg_cv));
                                                if (auto zt = try_zero_test(node->children[1 - ms], k_sh)) {
                                                    return zt;
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            // Distribute `>> shift` across `kOr(A, B)` when both sides are
                            // shifted-mask slices (e.g. `(((x << 3) & M) | (x >> 29)) >> 2`).
                            if (node->kind == Expr::Kind::kOr && node->children.size() == 2) {
                                const auto can_dist = [&](const Expr &side) {
                                    return side.kind == Expr::Kind::kConstant
                                        || MatchShiftedMaskSlice(side, bitwidth).has_value();
                                };
                                if (can_dist(*node->children[0]) && can_dist(*node->children[1])) {
                                    auto dl = self(self, std::move(node->children[0]), shift, out_dem);
                                    auto dr = self(self, std::move(node->children[1]), shift, out_dem);
                                    changed          = true;
                                    meaningful_prune = true;
                                    if (is_zero_on(*dl, out_dem)) { return dr; }
                                    if (is_zero_on(*dr, out_dem)) { return dl; }
                                    return Expr::BitwiseOr(std::move(dl), std::move(dr));
                                }
                            }
                            // Push `>> shift` across `kAnd(_, M)` -> `(inner >> shift) & (M >> shift)`.
                            if (node->kind == Expr::Kind::kAnd && node->children.size() == 2) {
                                for (size_t side = 0; side < 2; ++side) {
                                    if (node->children[side]->kind == Expr::Kind::kConstant) {
                                        const uint64_t shifted_mask =
                                            (node->children[side]->constant_val & full) >> shift;
                                        if ((shifted_mask & out_dem) == 0) {
                                            changed = true;
                                            if (node->children[1 - side]->kind != Expr::Kind::kConstant) {
                                                meaningful_prune = true;
                                            }
                                            return Expr::Constant(0);
                                        }
                                        auto base_shr = self(
                                            self, std::move(node->children[1 - side]), shift,
                                            out_dem & shifted_mask
                                        );
                                        changed = true;
                                        if ((shifted_mask & out_dem) == out_dem) {
                                            return base_shr;
                                        }
                                        return Expr::BitwiseAnd(
                                            std::move(base_shr), Expr::Constant(shifted_mask)
                                        );
                                    }
                                }
                            }
                            // Push `>> shift` across `kXor(A, C)` -> `(A >> shift) ^ (C >> shift)`.
                            if (node->kind == Expr::Kind::kXor && node->children.size() == 2) {
                                for (size_t side = 0; side < 2; ++side) {
                                    if (node->children[side]->kind == Expr::Kind::kConstant) {
                                        const uint64_t sc = (node->children[side]->constant_val & full) >> shift;
                                        auto inner_shr =
                                            self(self, std::move(node->children[1 - side]), shift, out_dem);
                                        changed = true;
                                        if ((sc & out_dem) == 0) {
                                            meaningful_prune = true;
                                            return inner_shr;
                                        }
                                        return Expr::BitwiseXor(std::move(inner_shr), Expr::Constant(sc));
                                    }
                                }
                            }
                            // Fold `(x * 2^b) >> shift` for ANY `b > 0, shift > 0`:
                            //   b == shift: `x & Bitmask(bw - shift)`
                            //   shift > b:  `(x >> (shift - b)) & Bitmask(bw - shift)`
                            //   b > shift:  `(x * 2^(b - shift)) & Bitmask(bw - shift)`
                            if (node->kind == Expr::Kind::kMul && node->children.size() == 2) {
                                for (size_t side = 0; side < 2; ++side) {
                                    if (node->children[side]->kind == Expr::Kind::kConstant) {
                                        const uint64_t cv = node->children[side]->constant_val & full;
                                        if (cv != 0 && std::has_single_bit(cv)) {
                                            const uint32_t b    = static_cast< uint32_t >(std::countr_zero(cv));
                                            const uint64_t keep = Bitmask(bitwidth - shift);
                                            if (b > 0) {
                                                auto inner       = std::move(node->children[1 - side]);
                                                changed          = true;
                                                meaningful_prune = true;
                                                std::unique_ptr< Expr > shifted;
                                                if (b == shift) {
                                                    shifted = std::move(inner);
                                                } else if (shift > b) {
                                                    shifted = self(self, std::move(inner), shift - b, out_dem & keep);
                                                } else {
                                                    shifted = Expr::Mul(
                                                        std::move(inner),
                                                        Expr::Constant(uint64_t{ 1 } << (b - shift))
                                                    );
                                                }
                                                if ((keep & out_dem) == out_dem) {
                                                    return shifted;
                                                }
                                                return Expr::BitwiseAnd(
                                                    std::move(shifted), Expr::Constant(keep)
                                                );
                                            }
                                        }
                                    }
                                }
                            }
                            // Fold `(x >> a) >> shift` -> `x >> (a + shift)`.
                            if (node->kind == Expr::Kind::kShr && node->children.size() == 1) {
                                const uint64_t total = node->constant_val + shift;
                                changed              = true;
                                meaningful_prune     = true;
                                if (total >= bitwidth) {
                                    return Expr::Constant(0);
                                }
                                return self(
                                    self, std::move(node->children[0]), static_cast< uint32_t >(total),
                                    out_dem
                                );
                            }
                            return Expr::LogicalShr(std::move(node), shift);
                        };
                        return fold_shr(fold_shr, std::move(c), s, demanded);
                    }
                    break;
                }
                case Expr::Kind::kAdd: {
                    if (expr.children.size() == 2) {
                        const uint32_t lo_dem = static_cast< uint32_t >(std::countr_zero(demanded));
                        uint64_t l_dem        = carry_mask;
                        uint64_t r_dem        = carry_mask;
                        if (lo_dem > 0) {
                            const uint64_t l_nz = (~ExprKnownZero(*expr.children[0], bitwidth)) & full;
                            const uint64_t r_nz = (~ExprKnownZero(*expr.children[1], bitwidth)) & full;
                            // Monotone carry-barrier drop: since `0 <= L <= l_nz` and
                            // `0 <= R <= r_nz` bitwise, the carry-in to bit `b` of `L + R`
                            // is bounded above by `((l_nz + r_nz) ^ l_nz ^ r_nz) >> b`.
                            // If bit `b <= lo_dem` has zero max carry-in and one operand has
                            // no live bits at or above `b`, that operand cannot affect
                            // `demanded` and drops completely.
                            const unsigned __int128 carry_into =
                                (static_cast< unsigned __int128 >(l_nz)
                                 + static_cast< unsigned __int128 >(r_nz))
                                ^ static_cast< unsigned __int128 >(l_nz)
                                ^ static_cast< unsigned __int128 >(r_nz);
                            uint32_t barrier = 0;
                            for (uint32_t b = lo_dem; b >= 1; --b) {
                                if (((carry_into >> b) & 1U) == 0U) {
                                    barrier = b;
                                    break;
                                }
                            }
                            if (barrier > 0) {
                                const uint64_t hi_from_barrier = barrier >= bitwidth
                                    ? 0ULL
                                    : ((~Bitmask(barrier)) & full);
                                if ((r_nz & hi_from_barrier) == 0) {
                                    changed = true;
                                    if (r_nz != 0
                                        || expr.children[1]->kind != Expr::Kind::kConstant)
                                    {
                                        meaningful_prune = true;
                                    }
                                    return PruneUndemandedBits(
                                        *expr.children[0], demanded, bitwidth, changed,
                                        meaningful_prune, depth + 1
                                    );
                                }
                                if ((l_nz & hi_from_barrier) == 0) {
                                    changed = true;
                                    if (l_nz != 0
                                        || expr.children[0]->kind != Expr::Kind::kConstant)
                                    {
                                        meaningful_prune = true;
                                    }
                                    return PruneUndemandedBits(
                                        *expr.children[1], demanded, bitwidth, changed,
                                        meaningful_prune, depth + 1
                                    );
                                }
                            }
                            // Only strip low bits on ONE operand (using the OTHER operand's
                            // guaranteed trailing zeros) so we never simultaneously drop
                            // alignment masks on both sides and create a spurious carry.
                            const uint32_t l_tz = l_nz == 0 ? bitwidth
                                                            : static_cast< uint32_t >(std::countr_zero(l_nz));
                            const uint32_t r_tz = r_nz == 0 ? bitwidth
                                                            : static_cast< uint32_t >(std::countr_zero(r_nz));
                            if (r_tz >= l_tz && r_tz > 0) {
                                const uint32_t clear_lo = std::min(lo_dem, r_tz);
                                l_dem &= ~Bitmask(clear_lo);
                            } else if (l_tz > 0) {
                                const uint32_t clear_lo = std::min(lo_dem, l_tz);
                                r_dem &= ~Bitmask(clear_lo);
                            }
                        }
                        auto l = PruneUndemandedBits(*expr.children[0], l_dem, bitwidth, changed, meaningful_prune, depth + 1);
                        auto r = PruneUndemandedBits(*expr.children[1], r_dem, bitwidth, changed, meaningful_prune, depth + 1);
                        if (is_zero_on(*l, l_dem)) {
                            changed = true;
                            if (expr.children[0]->kind != Expr::Kind::kConstant) {
                                meaningful_prune = true;
                            }
                            return r;
                        }
                        if (is_zero_on(*r, r_dem)) {
                            changed = true;
                            if (expr.children[1]->kind != Expr::Kind::kConstant) {
                                meaningful_prune = true;
                            }
                            return l;
                        }
                        if (l->kind == Expr::Kind::kConstant && r->kind == Expr::Kind::kConstant) {
                            changed = true;
                            return Expr::Constant((l->constant_val + r->constant_val) & full);
                        }
                        // Flatten nested `kAdd`/`kNeg` to cancel structurally identical
                        // opposite-sign terms (`(A + T) - (B + T) == A - B`).
                        if (l->kind == Expr::Kind::kAdd || r->kind == Expr::Kind::kAdd
                            || l->kind == Expr::Kind::kNeg || r->kind == Expr::Kind::kNeg)
                        {
                            struct AddTerm
                            {
                                bool neg;
                                const Expr *node;
                            };
                            std::vector< AddTerm > aterms;
                            auto collect_add = [&](auto &self, const Expr &n, bool neg) -> void {
                                if (n.kind == Expr::Kind::kAdd && n.children.size() == 2) {
                                    self(self, *n.children[0], neg);
                                    self(self, *n.children[1], neg);
                                } else if (n.kind == Expr::Kind::kNeg && n.children.size() == 1) {
                                    self(self, *n.children[0], !neg);
                                } else {
                                    aterms.push_back({ neg, &n });
                                }
                            };
                            collect_add(collect_add, *l, false);
                            collect_add(collect_add, *r, false);
                            bool canceled = false;
                            for (size_t i = 0; i < aterms.size(); ++i) {
                                if (aterms[i].node == nullptr) { continue; }
                                for (size_t j = i + 1; j < aterms.size(); ++j) {
                                    if (aterms[j].node != nullptr
                                        && aterms[j].neg != aterms[i].neg
                                        && ExprStructurallyEqual(*aterms[i].node, *aterms[j].node))
                                    {
                                        aterms[i].node = nullptr;
                                        aterms[j].node = nullptr;
                                        canceled       = true;
                                        break;
                                    }
                                }
                            }
                            if (canceled) {
                                changed          = true;
                                meaningful_prune = true;
                                std::unique_ptr< Expr > acc;
                                for (const auto &t : aterms) {
                                    if (t.node == nullptr) { continue; }
                                    auto piece = t.neg ? Expr::Negate(CloneExpr(*t.node))
                                                       : CloneExpr(*t.node);
                                    acc = acc ? Expr::Add(std::move(acc), std::move(piece))
                                              : std::move(piece);
                                }
                                return acc ? std::move(acc) : Expr::Constant(0);
                            }
                        }
                        // Scaled adjacent-shift cancellation:
                        // `((X >> s) & M) - ((X >> (s + tz)) & M2)` where `tz = countr_zero(M) > 0`
                        // and `M >> tz` agrees with the live bits of `X >> (s + tz)` equals
                        // `((1 << tz) - 1) * ((X >> (s + tz)) & (M >> tz))` (which for `tz == 1`
                        // collapses directly to `(X >> (s + 1)) & (M >> 1)`).
                        auto try_scaled_shift_sub = [&](const Expr &pos, const Expr &neg_wrap) -> std::unique_ptr< Expr > {
                            if (neg_wrap.kind != Expr::Kind::kNeg || neg_wrap.children.size() != 1) {
                                return nullptr;
                            }
                            auto sp = MatchShiftedMaskSlice(pos, bitwidth);
                            auto sn = MatchShiftedMaskSlice(*neg_wrap.children[0], bitwidth);
                            if (!sp || !sn || sp->shift < 0 || sn->shift <= sp->shift || sp->mask == 0) {
                                return nullptr;
                            }
                            if (!ExprStructurallyEqual(*sp->base, *sn->base)) {
                                return nullptr;
                            }
                            const uint32_t tz = static_cast< uint32_t >(std::countr_zero(sp->mask));
                            if (tz == 0 || sp->shift + static_cast< int32_t >(tz) != sn->shift) {
                                return nullptr;
                            }
                            const uint64_t scaled_m = sp->mask >> tz;
                            const uint64_t base_nz  = (~ExprKnownZero(*sp->base, bitwidth)) & full;
                            const uint64_t live_sh  = (base_nz >> static_cast< uint32_t >(sn->shift)) & full;
                            if ((scaled_m & live_sh) != (sn->mask & live_sh)) {
                                return nullptr;
                            }
                            changed          = true;
                            meaningful_prune = true;
                            auto core = BuildShiftedMaskSlice(
                                *sn->base, sn->shift, sn->mask & live_sh, carry_mask, bitwidth
                            );
                            const uint64_t coeff = (uint64_t{ 1 } << tz) - 1;
                            if (coeff == 1) {
                                return core;
                            }
                            return Expr::Mul(Expr::Constant(coeff), std::move(core));
                        };
                        if (auto folded = try_scaled_shift_sub(*l, *r)) {
                            return folded;
                        }
                        if (auto folded = try_scaled_shift_sub(*r, *l)) {
                            return folded;
                        }
                        return Expr::Add(std::move(l), std::move(r));
                    }
                    break;
                }
                case Expr::Kind::kMul: {
                    if (expr.children.size() == 2) {
                        for (size_t side = 0; side < 2; ++side) {
                            if (expr.children[side]->kind == Expr::Kind::kConstant) {
                                const uint64_t cv = expr.children[side]->constant_val & full;
                                if (cv == 0) {
                                    changed = true;
                                    if (expr.children[1 - side]->kind != Expr::Kind::kConstant) {
                                        meaningful_prune = true;
                                    }
                                    return Expr::Constant(0);
                                }
                                const uint32_t tz = static_cast< uint32_t >(std::countr_zero(cv));
                                if (tz >= low_width) {
                                    changed = true;
                                    if (expr.children[1 - side]->kind != Expr::Kind::kConstant) {
                                        meaningful_prune = true;
                                    }
                                    return Expr::Constant(0);
                                }
                                const bool is_shl = std::has_single_bit(cv);
                                const uint64_t child_dem =
                                    is_shl ? ((demanded >> tz) & full) : Bitmask(low_width - tz);
                                if (child_dem == 0) {
                                    changed = true;
                                    if (expr.children[1 - side]->kind != Expr::Kind::kConstant) {
                                        meaningful_prune = true;
                                    }
                                    return Expr::Constant(0);
                                }
                                auto other = PruneUndemandedBits(
                                    *expr.children[1 - side], child_dem, bitwidth, changed, meaningful_prune, depth + 1
                                );
                                if (is_zero_on(*other, child_dem)) {
                                    changed = true;
                                    if (expr.children[1 - side]->kind != Expr::Kind::kConstant) {
                                        meaningful_prune = true;
                                    }
                                    return Expr::Constant(0);
                                }
                                if (other->kind == Expr::Kind::kConstant) {
                                    changed = true;
                                    return Expr::Constant((other->constant_val * cv) & full);
                                }
                                if (cv == 1) {
                                    changed = true;
                                    return other;
                                }
                                // Fold `mul(mul(X, C1), C2) -> mul(X, (C1 * C2) & full)`.
                                if (other->kind == Expr::Kind::kMul && other->children.size() == 2) {
                                    for (size_t ms = 0; ms < 2; ++ms) {
                                        if (other->children[ms]->kind == Expr::Kind::kConstant) {
                                            const uint64_t prod =
                                                ((other->children[ms]->constant_val & full) * cv) & full;
                                            changed          = true;
                                            meaningful_prune = true;
                                            if (prod == 0) {
                                                return Expr::Constant(0);
                                            }
                                            if (prod == 1) {
                                                return std::move(other->children[1 - ms]);
                                            }
                                            return Expr::Mul(
                                                std::move(other->children[1 - ms]),
                                                Expr::Constant(prod)
                                            );
                                        }
                                    }
                                }
                                // Exact bit-slice identity for `((x >> a) & M) << b` with `a >= b`:
                                // `((x >> a) & M) << b == (x >> (a - b)) & ((M & Bitmask(bw - a)) << b)`.
                                // Also distribute `<< b` across `(((x >> a) & M) ^ K) << b`.
                                if (is_shl && tz > 0) {
                                    if (other->kind == Expr::Kind::kXor && other->children.size() == 2) {
                                        for (size_t xs = 0; xs < 2; ++xs) {
                                            if (other->children[xs]->kind == Expr::Kind::kConstant) {
                                                if (auto slice = MatchShiftedMaskSlice(
                                                        *other->children[1 - xs], bitwidth
                                                    );
                                                    slice && slice->shift >= static_cast< int32_t >(tz))
                                                {
                                                    const uint32_t s_pos   = static_cast< uint32_t >(slice->shift);
                                                    const uint32_t net_shr = s_pos - tz;
                                                    const uint64_t net_mask =
                                                        ((slice->mask & Bitmask(bitwidth - s_pos)) << tz)
                                                        & full;
                                                    const uint64_t shifted_k =
                                                        ((other->children[xs]->constant_val & full) << tz) & full;
                                                    changed          = true;
                                                    meaningful_prune = true;
                                                    auto base_clone  = CloneExpr(*slice->base);
                                                    auto shifted     = net_shr == 0
                                                        ? std::move(base_clone)
                                                        : Expr::LogicalShr(std::move(base_clone), net_shr);
                                                    std::unique_ptr< Expr > part =
                                                        (net_mask & demanded) == demanded
                                                        ? std::move(shifted)
                                                        : Expr::BitwiseAnd(
                                                              std::move(shifted),
                                                              Expr::Constant(net_mask)
                                                          );
                                                    if ((shifted_k & demanded) == 0) {
                                                        return part;
                                                    }
                                                    return Expr::BitwiseXor(
                                                        std::move(part),
                                                        Expr::Constant(shifted_k & demanded)
                                                    );
                                                }
                                            }
                                        }
                                    }
                                    if (auto slice = MatchShiftedMaskSlice(*other, bitwidth);
                                        slice && slice->shift > 0)
                                    {
                                        const uint32_t s_pos = static_cast< uint32_t >(slice->shift);
                                        const uint64_t net_mask =
                                            ((slice->mask & Bitmask(bitwidth - s_pos)) << tz) & full;
                                        changed          = true;
                                        meaningful_prune = true;
                                        if ((net_mask & demanded) == 0) {
                                            return Expr::Constant(0);
                                        }
                                        const int32_t net_shift = slice->shift - static_cast< int32_t >(tz);
                                        return BuildShiftedMaskSlice(
                                            *slice->base, net_shift, net_mask, demanded, bitwidth
                                        );
                                    }
                                }
                                return Expr::Mul(std::move(other), Expr::Constant(cv));
                            }
                        }
                        auto l = PruneUndemandedBits(*expr.children[0], carry_mask, bitwidth, changed, meaningful_prune, depth + 1);
                        auto r = PruneUndemandedBits(*expr.children[1], carry_mask, bitwidth, changed, meaningful_prune, depth + 1);
                        if (is_zero_on(*l, carry_mask) || is_zero_on(*r, carry_mask)) {
                            changed = true;
                            if ((is_zero_on(*l, carry_mask) && expr.children[0]->kind != Expr::Kind::kConstant)
                                || (is_zero_on(*r, carry_mask) && expr.children[1]->kind != Expr::Kind::kConstant))
                            {
                                meaningful_prune = true;
                            }
                            return Expr::Constant(0);
                        }
                        return Expr::Mul(std::move(l), std::move(r));
                    }
                    break;
                }
                case Expr::Kind::kNeg: {
                    if (expr.children.size() == 1) {
                        auto c = PruneUndemandedBits(*expr.children[0], carry_mask, bitwidth, changed, meaningful_prune, depth + 1);
                        if (is_zero_on(*c, carry_mask)) {
                            changed = true;
                            if (expr.children[0]->kind != Expr::Kind::kConstant) {
                                meaningful_prune = true;
                            }
                            return Expr::Constant(0);
                        }
                        if (c->kind == Expr::Kind::kConstant) {
                            changed = true;
                            return Expr::Constant((0ULL - c->constant_val) & full);
                        }
                        if (demanded == 1) {
                            const uint64_t bkz = ExprKnownZero(*c, bitwidth);
                            if ((bkz & (full & ~uint64_t{ 1 })) == (full & ~uint64_t{ 1 })) {
                                changed          = true;
                                meaningful_prune = true;
                                return c;
                            }
                        }
                        return Expr::Negate(std::move(c));
                    }
                    break;
                }
                case Expr::Kind::kCmpEq: {
                    if (expr.children.size() == 2) {
                        for (size_t side = 0; side < 2; ++side) {
                            if (expr.children[side]->kind == Expr::Kind::kConstant) {
                                const uint64_t cv = expr.children[side]->constant_val & full;
                                if (cv == 0 || cv == 1) {
                                    const uint64_t okz =
                                        ExprKnownZero(*expr.children[1 - side], bitwidth);
                                    if ((okz & (full & ~uint64_t{ 1 })) == (full & ~uint64_t{ 1 })) {
                                        auto pruned_other = PruneUndemandedBits(
                                            *expr.children[1 - side], 1, bitwidth, changed,
                                            meaningful_prune, depth + 1
                                        );
                                        // `cmp.eq(b, 0/1)` always has bits `1..bw-1` equal to 0.
                                        // Pruning `b` under `demanded == 1` may drop an outer `& 1`
                                        // mask, so re-mask when any bit above bit 0 is demanded.
                                        const uint64_t hi_dem = demanded & ~uint64_t{ 1 };
                                        if (hi_dem != 0
                                            && (ExprKnownZero(*pruned_other, bitwidth) & hi_dem) != hi_dem)
                                        {
                                            pruned_other = Expr::BitwiseAnd(
                                                std::move(pruned_other), Expr::Constant(1)
                                            );
                                        }
                                        changed          = true;
                                        meaningful_prune = true;
                                        return cv == 1
                                            ? std::move(pruned_other)
                                            : Expr::BitwiseXor(
                                                  std::move(pruned_other), Expr::Constant(1)
                                              );
                                    }
                                }
                            }
                        }
                    }
                    break;
                }
                case Expr::Kind::kNot: {
                    if (expr.children.size() == 1) {
                        auto c = PruneUndemandedBits(*expr.children[0], demanded, bitwidth, changed, meaningful_prune, depth + 1);
                        if (c->kind == Expr::Kind::kConstant) {
                            changed = true;
                            return Expr::Constant((~c->constant_val) & full);
                        }
                        return Expr::BitwiseNot(std::move(c));
                    }
                    break;
                }
                default:
                    break;
            }
            return CloneExpr(expr);
        }

        // A rewrite of `expr` that agrees with it on the bits of `mask`, with
        // the bits above free.
        //
        // Every operator but a right shift is a homomorphism of the ring, so
        // without shifts the low bits of the result are the result computed in
        // the narrower ring, and the expression is solved there. With shifts
        // over sums the ring cannot be narrowed - the shifted-in bits come from
        // above it - but the shifts can be lifted out: `2^s * (L >> s)` is
        // `L - (L mod 2^s)`, so `2^s * expr` is shift-free, and its solution
        // divided back by `2^s` is right on every bit below the top `s`. The
        // outcome's expression is in the index space of its `real_vars`, as
        // `Simplify` returns it, and it has been checked against the input on
        // the demanded bits at full width.
        constexpr uint8_t kMaxDemandedRecursionDepth = 2;
        constexpr size_t kMaxPreSimplifyNodes        = 1024;

        std::optional< SimplifyOutcome > SolveShiftedOperand(
            const std::vector< std::string > &vars, const Expr &expr, uint64_t mask,
            const Options &opts
        );

        std::optional< SimplifyOutcome > SolveUnderDemandedMask(
            const std::vector< std::string > &vars, const Expr &expr, uint64_t mask,
            const Options &opts
        ) {
            const uint32_t bitwidth = opts.bitwidth;
            const uint32_t width    = DemandedWidth(mask, bitwidth);
            if (width == 0) { return std::nullopt; }
            const auto num_vars   = static_cast< uint32_t >(vars.size());
            const size_t in_nodes = ExprNodeCount(expr);

            if (!opts.skip_prune && opts.demanded_recursion_depth < kMaxDemandedRecursionDepth
                && in_nodes <= kMaxPreSimplifyNodes)
            {
                bool pruned_any       = false;
                bool meaningful_prune = false;
                auto pruned           = PruneUndemandedBits(
                    expr, mask, bitwidth, pruned_any, meaningful_prune
                );
                if (pruned_any && meaningful_prune && pruned != nullptr
                    && !ExprStructurallyEqual(*pruned, expr)
                    && ExprNodeCount(*pruned) < in_nodes)
                {
                    auto compressed = CloneExpr(*pruned);
                    auto real_vars  = CompressToSupport(*compressed, vars);
                    const bool dropped_vars = real_vars.size() < vars.size();
                    const bool minimal_cmp  = IsMinimalComparisonForm(*compressed)
                        && (!ContainsComparison(expr) || ExprNodeCount(*compressed) * 2 <= in_nodes);
                    // Never hijack a comparison-bearing tree (such as `select(c, A, 0)`
                    // whose lowering contains `| (~(-c) & 0)`) unless pruning actually
                    // eliminated at least one live variable or collapsed the entire tree
                    // to a minimal single-comparison form.
                    if (!ContainsComparison(*compressed) || dropped_vars || minimal_cmp) {
                        // Try solving the pruned expression further first; if the solver
                        // cannot shrink it more, return the pruned form itself when verified.
                        Options inner                  = opts;
                        inner.demanded_mask            = mask;
                        inner.evaluator                = Evaluator{};
                        inner.demanded_recursion_depth = static_cast< uint8_t >(opts.demanded_recursion_depth + 1);
                        inner.skip_prune               = true;
                        auto sig                       = EvaluateBooleanSignature(
                            *compressed, static_cast< uint32_t >(real_vars.size()), bitwidth
                        );
                        auto deeper = Simplify(sig, real_vars, compressed.get(), inner);
                        if (deeper.has_value()
                            && deeper->kind == SimplifyOutcome::Kind::kSimplified
                            && deeper->expr != nullptr)
                        {
                            bool pruned_d     = false;
                            bool meaningful_d = false;
                            if (auto pd = PruneUndemandedBits(
                                    *deeper->expr, mask, bitwidth, pruned_d, meaningful_d
                                );
                                pruned_d && pd != nullptr
                                && ExprNodeCount(*pd) < ExprNodeCount(*deeper->expr))
                            {
                                deeper->expr = std::move(pd);
                            }
                            if (auto ok = VerifiedOnMask(
                                    vars, expr, std::move(deeper->expr),
                                    std::move(deeper->real_vars), mask, bitwidth
                                ))
                            {
                                return ok;
                            }
                        }
                        if (dropped_vars || minimal_cmp || ExprNodeCount(*compressed) <= 6
                            || ExprNodeCount(*compressed) * 2 <= in_nodes
                            || (!ContainsComparison(*compressed)
                                && IsBetter(
                                    ComputeCost(*compressed).cost, ComputeCost(expr).cost
                                )))
                        {
                            if (auto ok = VerifiedOnMask(
                                    vars, expr, std::move(compressed), std::move(real_vars), mask,
                                    bitwidth
                                ))
                            {
                                return ok;
                            }
                        }
                    }
                }
            }

            // A comparison is no homomorphism of the ring: narrowed, it compares
            // the low bits alone, and a check at random points almost never
            // lands where the two readings part. Try exact shift-identity
            // cancellation first (e.g., RCR-1 carry-select + `lshr(add/sub, 1)`),
            // which can eliminate the comparison completely.
            const auto try_shift_identities = [&]() -> std::optional< SimplifyOutcome > {
                if (opts.skip_shift_identities
                    || opts.demanded_recursion_depth >= kMaxDemandedRecursionDepth
                    || in_nodes > kMaxPreSimplifyNodes)
                {
                    return std::nullopt;
                }
                bool strictly_reduced = false;
                auto rewritten = RewriteShiftIdentities(expr, mask, bitwidth, &strictly_reduced);
                if (!rewritten) { return std::nullopt; }
                bool pruned_rw     = false;
                bool meaningful_rw = false;
                if (auto pruned = PruneUndemandedBits(*rewritten, mask, bitwidth, pruned_rw, meaningful_rw);
                    pruned_rw && pruned != nullptr && !ExprStructurallyEqual(*pruned, *rewritten))
                {
                    if (meaningful_rw && ExprNodeCount(*pruned) < ExprNodeCount(*rewritten)) {
                        strictly_reduced = true;
                    }
                    rewritten = std::move(pruned);
                }
                auto real_vars                 = CompressToSupport(*rewritten, vars);
                Options inner                  = opts;
                inner.demanded_mask            = mask;
                inner.evaluator                = Evaluator{};
                inner.demanded_recursion_depth = static_cast< uint8_t >(opts.demanded_recursion_depth + 1);
                inner.skip_shift_identities    = true;
                auto sig                       = EvaluateBooleanSignature(
                    *rewritten, static_cast< uint32_t >(real_vars.size()), bitwidth
                );
                auto deeper = Simplify(sig, real_vars, rewritten.get(), inner);
                if (deeper.has_value()
                    && deeper->kind == SimplifyOutcome::Kind::kSimplified
                    && deeper->expr != nullptr)
                {
                    if (auto ok = VerifiedOnMask(
                            vars, expr, std::move(deeper->expr), std::move(deeper->real_vars),
                            mask, bitwidth
                        ))
                    {
                        return ok;
                    }
                }
                if (strictly_reduced && !ContainsComparison(*rewritten)
                    && IsBetter(ComputeCost(*rewritten).cost, ComputeCost(expr).cost))
                {
                    if (auto ok = VerifiedOnMask(
                            vars, expr, std::move(rewritten), std::move(real_vars), mask, bitwidth
                        ))
                    {
                        return ok;
                    }
                }
                return std::nullopt;
            };

            if (ContainsComparison(expr)) {
                return try_shift_identities();
            }

            std::unique_ptr< Expr > candidate;
            std::vector< std::string > real_vars;

            if (!ContainsType(expr, Expr::Kind::kShr)) {
                if (width >= bitwidth) { return std::nullopt; }
                Options inner       = opts;
                inner.bitwidth      = width;
                inner.demanded_mask = UINT64_MAX;
                inner.evaluator     = Evaluator{};
                auto sig            = EvaluateBooleanSignature(expr, num_vars, width);
                auto result         = Simplify(sig, vars, &expr, inner);
                if (!result.has_value()
                    || result->kind != SimplifyOutcome::Kind::kSimplified) {
                    return std::nullopt;
                }
                candidate = std::move(result->expr);
                real_vars = std::move(result->real_vars);
            } else if (!HasShiftOverArithmetic(expr)) {
                // Every right shift in `expr` is over a pure bitwise atom: hide
                // those atom shifts as fresh variables so the narrowed ring of
                // `width` bits can simplify the surrounding arithmetic/bitwise tree.
                if (width >= bitwidth) { return std::nullopt; }
                std::vector< std::unique_ptr< Expr > > hidden;
                auto stripped = HideAtomShifts(expr, num_vars, hidden);
                if (!stripped || hidden.empty() || ContainsType(*stripped, Expr::Kind::kShr)) {
                    return std::nullopt;
                }
                std::vector< std::string > extended = vars;
                const std::unordered_set< std::string > taken(vars.begin(), vars.end());
                for (size_t index = 0, suffix = 0; index < hidden.size(); ++index) {
                    std::string name;
                    do {
                        name = "$shr" + std::to_string(suffix++);
                    } while (taken.contains(name));
                    extended.push_back(std::move(name));
                }
                if (extended.size() > std::min< size_t >(opts.max_vars, 12U)) {
                    return std::nullopt;
                }
                Options inner       = opts;
                inner.bitwidth      = width;
                inner.demanded_mask = UINT64_MAX;
                inner.evaluator     = Evaluator{};
                auto sig            = EvaluateBooleanSignature(
                    *stripped, static_cast< uint32_t >(extended.size()), width
                );
                auto result = Simplify(sig, extended, stripped.get(), inner);
                if (!result.has_value()
                    || result->kind != SimplifyOutcome::Kind::kSimplified
                    || result->expr == nullptr)
                {
                    return std::nullopt;
                }
                auto solved = std::move(result->expr);
                if (!result->real_vars.empty()) {
                    auto support = TryBuildVarSupport(extended, result->real_vars);
                    if (!support.has_value()) { return std::nullopt; }
                    RemapVarIndices(*solved, *support);
                }
                candidate = RevealHidden(*solved, num_vars, hidden);
                real_vars = CompressToSupport(*candidate, vars);
            } else {
                // If `expr` is an outer right-shift (optionally masked/XORed by
                // constants) whose shifted operand itself contains a shift over
                // arithmetic, peel the outer shift via `SolveShiftedOperand`
                // BEFORE `LiftShifts` / `try_shift_identities()` can tear apart
                // the inner shifts prematurely.
                if (opts.read_shifted_operand) {
                    const Expr *peek = &expr;
                    while (peek->kind == Expr::Kind::kAnd && peek->children.size() == 2) {
                        if (peek->children[0]->kind == Expr::Kind::kConstant) {
                            peek = peek->children[1].get();
                        } else if (peek->children[1]->kind == Expr::Kind::kConstant) {
                            peek = peek->children[0].get();
                        } else {
                            break;
                        }
                    }
                    if (peek->kind == Expr::Kind::kXor && peek->children.size() == 2) {
                        if (peek->children[0]->kind == Expr::Kind::kConstant) {
                            peek = peek->children[1].get();
                        } else if (peek->children[1]->kind == Expr::Kind::kConstant) {
                            peek = peek->children[0].get();
                        }
                    }
                    if (peek->kind == Expr::Kind::kShr && peek->children.size() == 1
                        && peek->constant_val > 0 && peek->constant_val < bitwidth
                        && HasShiftOverArithmetic(*peek->children[0]))
                    {
                        if (auto peeled = SolveShiftedOperand(vars, expr, mask, opts)) {
                            return peeled;
                        }
                    }
                }

                // Peel an outer constant XOR (`inner ^ C`) before shift-lifting so
                // `inner` stays rooted at its additive sum (avoiding putting the entire
                // lifted sum underneath `^` where arithmetic-atom lifting would treat it
                // as a single opaque atom).
                if (expr.kind == Expr::Kind::kXor && expr.children.size() == 2) {
                    const Expr *inner_e = nullptr;
                    uint64_t xor_c      = 0;
                    if (expr.children[1]->kind == Expr::Kind::kConstant) {
                        inner_e = expr.children[0].get();
                        xor_c   = expr.children[1]->constant_val & Bitmask(bitwidth);
                    } else if (expr.children[0]->kind == Expr::Kind::kConstant) {
                        inner_e = expr.children[1].get();
                        xor_c   = expr.children[0]->constant_val & Bitmask(bitwidth);
                    }
                    if (inner_e != nullptr && HasShiftOverArithmetic(*inner_e)) {
                        if (auto inner_res = SolveUnderDemandedMask(vars, *inner_e, mask, opts);
                            inner_res.has_value()
                            && inner_res->kind == SimplifyOutcome::Kind::kSimplified
                            && inner_res->expr != nullptr)
                        {
                            auto reapplied = Expr::BitwiseXor(
                                std::move(inner_res->expr), Expr::Constant(xor_c & mask)
                            );
                            bool pruned_x     = false;
                            bool meaningful_x = false;
                            if (auto px = PruneUndemandedBits(
                                    *reapplied, mask, bitwidth, pruned_x, meaningful_x
                                );
                                pruned_x && px != nullptr)
                            {
                                reapplied = std::move(px);
                            }
                            if (auto ok = VerifiedOnMask(
                                    vars, expr, std::move(reapplied),
                                    std::move(inner_res->real_vars), mask, bitwidth
                                ))
                            {
                                return ok;
                            }
                        }
                    }
                }

                auto lifted = LiftShifts(expr, bitwidth);
                if (!lifted.has_value() || width + lifted->shift > bitwidth) {
                    // `LiftShifts` declines when a shift over arithmetic sits under
                    // a bitwise operator or shifts by `k > 1` with a non-zero carry
                    // constant; fall back to exact shift-identity rewriting.
                    return try_shift_identities();
                }

                std::vector< std::unique_ptr< Expr > > hidden;
                auto scaled = HideAtomShifts(*lifted->scaled, num_vars, hidden);
                // Named apart from every caller variable: the answer's
                // variables are mapped back by name.
                std::vector< std::string > extended = vars;
                const std::unordered_set< std::string > taken(vars.begin(), vars.end());
                for (size_t index = 0, suffix = 0; index < hidden.size(); ++index) {
                    std::string name;
                    do {
                        name = "$shr" + std::to_string(suffix++);
                    } while (taken.contains(name));
                    extended.push_back(std::move(name));
                }
                if (extended.size() > kMaxInputVars) { return try_shift_identities(); }

                // The scaled expression is only needed below the top `shift`
                // bits of the demanded width, and the recursion narrows to that.
                Options inner       = opts;
                inner.demanded_mask = Bitmask(width + lifted->shift);
                inner.evaluator     = Evaluator{};
                inner.skip_prune    = false;
                auto sig            = EvaluateBooleanSignature(
                    *scaled, static_cast< uint32_t >(extended.size()), bitwidth
                );
                auto result = Simplify(sig, extended, scaled.get(), inner);
                if (!result.has_value()
                    || result->kind != SimplifyOutcome::Kind::kSimplified) {
                    return try_shift_identities();
                }

                // Back in the extended index space, divided, the shifts put
                // back, and the variables compressed onto those still read.
                auto solved = std::move(result->expr);
                if (!result->real_vars.empty()) {
                    auto support = TryBuildVarSupport(extended, result->real_vars);
                    if (!support.has_value()) { return try_shift_identities(); }
                    RemapVarIndices(*solved, *support);
                }
                auto quotient =
                    DivideByPowerOfTwo(*solved, lifted->shift, bitwidth, width + lifted->shift);
                if (!quotient) { return try_shift_identities(); }
                candidate = RevealHidden(*quotient, num_vars, hidden);
                {
                    bool pruned_q     = false;
                    bool meaningful_q = false;
                    if (auto pq = PruneUndemandedBits(
                            *candidate, mask, bitwidth, pruned_q, meaningful_q
                        );
                        pruned_q && pq != nullptr
                        && ExprNodeCount(*pq) < ExprNodeCount(*candidate))
                    {
                        candidate = std::move(pq);
                    }
                }
                real_vars = CompressToSupport(*candidate, vars);
                // When shift-lifting eliminated all right-shifts, one bounded
                // narrowing polish at `width` can collapse residual masked sums
                // (e.g. `-(x & M) + C -> (~x) & M -> ~x` under `mask`).
                if (hidden.empty() && !ContainsType(*candidate, Expr::Kind::kShr)
                    && !ContainsComparison(*candidate) && width < bitwidth
                    && opts.demanded_recursion_depth < kMaxDemandedRecursionDepth)
                {
                    Options polish                  = opts;
                    polish.bitwidth                 = width;
                    polish.demanded_mask            = mask & Bitmask(width);
                    polish.evaluator                = Evaluator{};
                    polish.demanded_recursion_depth =
                        static_cast< uint8_t >(opts.demanded_recursion_depth + 1);
                    auto ps = EvaluateBooleanSignature(
                        *candidate, static_cast< uint32_t >(real_vars.size()), width
                    );
                    auto polished = Simplify(ps, real_vars, candidate.get(), polish);
                    if (polished.has_value()
                        && polished->kind == SimplifyOutcome::Kind::kSimplified
                        && polished->expr != nullptr
                        && IsBetter(
                            ComputeCost(*polished->expr).cost, ComputeCost(*candidate).cost
                        ))
                    {
                        auto p_vars = polished->real_vars.empty() ? real_vars : polished->real_vars;
                        if (auto ok = VerifiedOnMask(
                                vars, expr, CloneExpr(*polished->expr), p_vars, mask, bitwidth
                            ))
                        {
                            return ok;
                        }
                    }
                }
            }

            // The check is on the demanded bits alone, at full width and in the
            // original variable space.
            if (auto ok = VerifiedOnMask(
                    vars, expr, std::move(candidate), std::move(real_vars), mask, bitwidth
                ))
            {
                return ok;
            }
            return try_shift_identities();
        }

        // `expr`, a right shift by a constant `k` (optionally masked by a
        // constant `C`) read on the bits `mask`, as its operand read on the
        // bits `(mask & C) << k`, shifted back and masked
        // (`Options::read_shifted_operand`). The operand agrees with the answer
        // on the bits the shift brings down to `mask & C`, so the shifted
        // answer agrees with `expr` there; it is checked on `mask` at full
        // width like every demanded-mask answer.
        std::optional< SimplifyOutcome > SolveShiftedOperand(
            const std::vector< std::string > &vars, const Expr &expr, uint64_t mask,
            const Options &opts
        ) {
            const uint32_t bitwidth = opts.bitwidth;
            if (!opts.read_shifted_operand) {
                return std::nullopt;
            }
            const Expr *cur     = &expr;
            uint64_t and_mask   = Bitmask(bitwidth);
            uint64_t xor_const  = 0;
            bool has_outer_mask = false;
            while (cur->kind == Expr::Kind::kAnd && cur->children.size() == 2) {
                bool peeled = false;
                for (size_t side = 0; side < 2; ++side) {
                    if (cur->children[side]->kind == Expr::Kind::kConstant) {
                        and_mask      &= cur->children[side]->constant_val & Bitmask(bitwidth);
                        cur            = cur->children[1 - side].get();
                        has_outer_mask = true;
                        peeled         = true;
                        break;
                    }
                }
                if (!peeled) {
                    break;
                }
            }
            if (cur->kind == Expr::Kind::kXor && cur->children.size() == 2) {
                if (cur->children[1]->kind == Expr::Kind::kConstant) {
                    xor_const = cur->children[1]->constant_val & Bitmask(bitwidth);
                    cur       = cur->children[0].get();
                } else if (cur->children[0]->kind == Expr::Kind::kConstant) {
                    xor_const = cur->children[0]->constant_val & Bitmask(bitwidth);
                    cur       = cur->children[1].get();
                }
            }
            const Expr *shr_node =
                (cur->kind == Expr::Kind::kShr && cur->children.size() == 1) ? cur : nullptr;
            if (shr_node == nullptr || shr_node->constant_val == 0
                || shr_node->constant_val >= bitwidth)
            {
                return std::nullopt;
            }
            const uint64_t eff_mask = mask & and_mask;
            xor_const              &= eff_mask;
            if (eff_mask == 0) {
                return VerifiedOnMask(
                    vars, expr, Expr::Constant(0), {}, mask, bitwidth
                );
            }
            const uint64_t operand_mask = (eff_mask << shr_node->constant_val) & Bitmask(bitwidth);
            if (operand_mask == 0) {
                return VerifiedOnMask(
                    vars, expr, Expr::Constant(xor_const), {}, mask, bitwidth
                );
            }
            const Expr &operand = *shr_node->children[0];
            Options inner       = opts;
            inner.demanded_mask = operand_mask;
            inner.evaluator     = Evaluator{};
            auto sig            = EvaluateBooleanSignature(
                operand, static_cast< uint32_t >(vars.size()), bitwidth
            );
            auto result = Simplify(sig, vars, &operand, inner);
            if (!result.has_value() || result->kind != SimplifyOutcome::Kind::kSimplified
                || result->expr == nullptr)
            {
                return std::nullopt;
            }
            auto solved_inner = std::move(result->expr);
            uint64_t rem_xor  = xor_const;
            if (rem_xor != 0) {
                const uint32_t k      = static_cast< uint32_t >(shr_node->constant_val);
                const uint64_t hi_xor = (k < bitwidth) ? (rem_xor >> (bitwidth - k)) : rem_xor;
                if (hi_xor == 0) {
                    auto folded_in = Expr::BitwiseXor(
                        CloneExpr(*solved_inner),
                        Expr::Constant((rem_xor << k) & Bitmask(bitwidth))
                    );
                    bool pruned_x     = false;
                    bool meaningful_x = false;
                    if (auto px = PruneUndemandedBits(
                            *folded_in, operand_mask, bitwidth, pruned_x, meaningful_x
                        );
                        pruned_x && px != nullptr
                        && ExprNodeCount(*px) <= ExprNodeCount(*solved_inner))
                    {
                        solved_inner = std::move(px);
                        rem_xor      = 0;
                    }
                }
            }
            auto shifted = Expr::LogicalShr(std::move(solved_inner), shr_node->constant_val);
            if (rem_xor != 0) {
                shifted = Expr::BitwiseXor(std::move(shifted), Expr::Constant(rem_xor));
            }
            if (has_outer_mask && (mask & ~and_mask) != 0) {
                shifted = Expr::BitwiseAnd(std::move(shifted), Expr::Constant(and_mask));
            }
            return VerifiedOnMask(
                vars, expr, std::move(shifted), std::move(result->real_vars), mask, bitwidth
            );
        }

    } // namespace

    namespace {
        Result< SimplifyOutcome > SimplifyUnchecked(
            const std::vector< uint64_t > &sig, const std::vector< std::string > &vars,
            const Expr *input_expr, const Options &opts
        );

        // The largest variable index `expr` reads, plus one.
        uint32_t VariableBound(const Expr &expr) {
            uint32_t bound = expr.kind == Expr::Kind::kVariable ? expr.var_index + 1 : 0;
            for (const auto &child : expr.children) {
                bound = std::max(bound, VariableBound(*child));
            }
            return bound;
        }

        // `outcome.expr` in the index space of `vars`, or null when its
        // variables cannot be placed there.
        std::unique_ptr< Expr > InInputSpace(
            const SimplifyOutcome &outcome, const std::vector< std::string > &vars
        ) {
            auto answer = CloneExpr(*outcome.expr);
            if (outcome.real_vars.empty() || outcome.real_vars.size() == vars.size()) {
                return answer;
            }
            const auto support = TryBuildVarSupport(vars, outcome.real_vars);
            if (!support.has_value()) { return nullptr; }
            RemapVarIndices(*answer, *support);
            return answer;
        }

        // Whether the answer `Simplify` is about to give agrees with its input
        // on the demanded bits, at full width. The orchestrator checks the
        // candidate it picks, but several paths return before it - the
        // demanded-mask and dynamic-mask solves, the seeds - and the one it
        // checks is rewritten once more (`CleanupFinalExpr`) after the check;
        // this is the one check every answer passes through.
        bool AgreesWithInput(
            const SimplifyOutcome &outcome, const std::vector< std::string > &vars,
            const Expr *input_expr, const Options &opts
        ) {
            if (input_expr == nullptr && !opts.evaluator) { return true; }
            auto answer = InInputSpace(outcome, vars);
            if (answer == nullptr) { return false; }
            const uint64_t mask = opts.demanded_mask & Bitmask(opts.bitwidth);
            const Evaluator truth =
                opts.evaluator ? opts.evaluator : Evaluator::FromExpr(*input_expr, opts.bitwidth);
            const auto kArity = static_cast< uint32_t >(vars.size());
            if (mask == Bitmask(opts.bitwidth)) {
                return FullWidthCheckEval(
                           truth, kArity, *answer, opts.bitwidth, kFinalAnswerProbeCount
                )
                    .passed;
            }
            const Evaluator masked(
                [truth, mask](const std::vector< uint64_t > &values) {
                    return truth(values) & mask;
                },
                kArity, EvaluatorTraceKind::kNone
            );
            auto masked_answer = Expr::BitwiseAnd(std::move(answer), Expr::Constant(mask));
            return FullWidthCheckEval(
                       masked, kArity, *masked_answer, opts.bitwidth, kFinalAnswerProbeCount
            )
                .passed;
        }

        // Whether an answer for an input holding a comparison is proved. A
        // comparison is true on a vanishing fraction of its inputs, so no
        // probe - the orchestrator's evidence - is evidence about it; only the
        // ring normal form proves such an answer without a solver.
        bool ProvedOverComparisons(
            const SimplifyOutcome &outcome, const std::vector< std::string > &vars,
            const Expr &input_expr, const Options &opts
        ) {
            auto answer = InInputSpace(outcome, vars);
            if (answer == nullptr) { return false; }
            const uint64_t mask = opts.demanded_mask & Bitmask(opts.bitwidth);
            if (mask == Bitmask(opts.bitwidth)) {
                return ProveEqualByRingNormalForm(input_expr, *answer, opts.bitwidth);
            }
            const auto masked_input =
                Expr::BitwiseAnd(CloneExpr(input_expr), Expr::Constant(mask));
            const auto masked_answer = Expr::BitwiseAnd(std::move(answer), Expr::Constant(mask));
            return ProveEqualByRingNormalForm(*masked_input, *masked_answer, opts.bitwidth);
        }
    } // namespace

    // A result has to be a function of the inputs. The lifting passes stand a
    // subexpression in for a fresh variable (`v0`, `r0`, ...) and substitute it
    // back once the outer expression is solved; a path that does not leaves the
    // stand-in in the result - on the QSynth set, 21 of 468 "simplified"
    // expressions - and a result over a variable nobody supplies is no
    // simplification at all: a host cannot build it, and a check that
    // evaluates it reads past the end of its inputs. Such a result is
    // reported as unsupported.
    Result< SimplifyOutcome > Simplify(
        const std::vector< uint64_t > &sig, const std::vector< std::string > &vars,
        const Expr *input_expr, const Options &opts
    ) {
        if (opts.bitwidth == 0 || opts.bitwidth > 64) {
            return Err< SimplifyOutcome >(
                CobraError::kInvalidArgument,
                "bitwidth must be in [1, 64]; got " + std::to_string(opts.bitwidth)
            );
        }
        std::optional< ProbeConstantsScope > probes;
        if (input_expr != nullptr) { probes.emplace(*input_expr); }
        // The search is given the expression with its low-bit masks read in
        // (`NormalizeLowBitMasks`): the same function, in which a value computed
        // narrow and widened is the atom it truncates. Everything the answer is
        // held against below stays the input as given.
        std::unique_ptr< Expr > normalized;
        if (input_expr != nullptr) {
            bool changed = false;
            normalized   = NormalizeLowBitMasks(*input_expr, opts.bitwidth, changed);
            if (!changed) { normalized.reset(); }
        }
        // Build the compiled evaluator once when the caller gave an input AST
        // without an explicit evaluator so both `SimplifyUnchecked` and the final
        // `AgreesWithInput` check reuse the exact same compiled program.
        Options shared_opts = opts;
        if (input_expr != nullptr && !shared_opts.evaluator) {
            shared_opts.evaluator = Evaluator::FromExpr(*input_expr, opts.bitwidth);
        }
        auto result = SimplifyUnchecked(
            sig, vars, normalized ? normalized.get() : input_expr,
            normalized ? opts : shared_opts
        );
        if (!result.has_value() || result.value().kind != SimplifyOutcome::Kind::kSimplified
            || result.value().expr == nullptr)
        {
            return result;
        }
        auto &outcome      = result.value();
        const auto refuse  = [&](const char *reason) {
            outcome.kind     = SimplifyOutcome::Kind::kUnchangedUnsupported;
            outcome.expr     = input_expr != nullptr ? CloneExpr(*input_expr) : nullptr;
            outcome.real_vars.clear();
            outcome.verified = false;
            outcome.diag.reason_code =
                ReasonCode{ ReasonCategory::kGuardFailed, ReasonDomain::kOrchestrator, 0 };
            outcome.diag.reason = reason;
            return std::move(result);
        };
        const auto &names  = outcome.real_vars.empty() ? vars : outcome.real_vars;
        const bool foreign = std::any_of(
            outcome.real_vars.begin(), outcome.real_vars.end(), [&](const std::string &name) {
                return std::find(vars.begin(), vars.end(), name) == vars.end();
            }
        );
        if (foreign || VariableBound(*outcome.expr) > names.size()) {
            return refuse("the result reads a variable that is not an input");
        }
        // Final demanded-bit polish on simplified comparison-free outputs: strips
        // dead masks / shifted constants emitted by synthesis (e.g.
        // `(((x & 0xFFFFE000) ^ 0x100000000) >> 13) & 0x7FFFF` -> `(x >> 13) & 0x7FFFF`).
        if (!ContainsComparison(*outcome.expr)) {
            const uint64_t out_dem = opts.demanded_mask & Bitmask(opts.bitwidth);
            bool pruned_out        = false;
            bool meaningful_out    = false;
            if (auto polished = PruneUndemandedBits(
                    *outcome.expr, out_dem, opts.bitwidth, pruned_out, meaningful_out
                );
                pruned_out && polished != nullptr
                && ExprNodeCount(*polished) < ExprNodeCount(*outcome.expr))
            {
                SimplifyOutcome trial;
                trial.expr      = std::move(polished);
                trial.real_vars = CompressToSupport(*trial.expr, names);
                if (AgreesWithInput(trial, vars, input_expr, shared_opts)) {
                    outcome.expr      = std::move(trial.expr);
                    outcome.real_vars = std::move(trial.real_vars);
                }
            }
        }
        if (!AgreesWithInput(outcome, vars, input_expr, shared_opts)) {
            return refuse("the result disagrees with the input");
        }
        if (input_expr != nullptr && outcome.verified && ContainsComparison(*input_expr)) {
            outcome.verified = ProvedOverComparisons(outcome, vars, *input_expr, opts);
        }
        return result;
    }

    namespace {
    Result< SimplifyOutcome > SimplifyUnchecked(
        const std::vector< uint64_t > &sig, const std::vector< std::string > &vars,
        const Expr *input_expr, const Options &opts
    ) {
        COBRA_ZONE_N("Simplify");
        COBRA_ZONE_VALUE(static_cast< int64_t >(vars.size()));

        // Reject pathological input-variable counts before any
        // 2^vars.size() signature allocation runs. Without this gate
        // the with-AST path computes EvaluateBooleanSignature in
        // RunBuildSignatureState (and the dynamic-mask shortcut just
        // below) before reaching the post-elimination max_vars check,
        // turning any caller-supplied vars.size() into an unbounded
        // memory request.
        if (vars.size() > kMaxInputVars) {
            return Err< SimplifyOutcome >(
                CobraError::kTooManyVariables,
                "Input variable count (" + std::to_string(vars.size())
                    + ") exceeds kMaxInputVars (" + std::to_string(kMaxInputVars)
                    + "); a 2^vars.size() signature would exceed memory bounds. "
                      "Reduce vars or pre-eliminate aux variables before calling Simplify."
            );
        }

        // Reject malformed bitwidth at the public API boundary. bitwidth=0
        // makes Bitmask(0) return 0, silently masking every evaluator's
        // output to 0; bitwidth>64 has no meaningful interpretation in a
        // 64-bit modular ring and triggers shift UB downstream.
        if (opts.bitwidth == 0 || opts.bitwidth > 64) {
            return Err< SimplifyOutcome >(
                CobraError::kInvalidArgument,
                "bitwidth must be in [1, 64]; got " + std::to_string(opts.bitwidth)
            );
        }

        // Demanded bits: when the caller reads only some of the result's
        // bits, agreement on those is all a rewrite needs. Finding nothing
        // there costs nothing - an answer for every bit serves them too.
        if (input_expr != nullptr) {
            const uint64_t kFull    = Bitmask(opts.bitwidth);
            const uint64_t demanded = opts.demanded_mask & kFull;
            if (demanded != 0 && demanded != kFull) {
                if (auto masked = SolveUnderDemandedMask(vars, *input_expr, demanded, opts)) {
                    return Ok< SimplifyOutcome >(std::move(*masked));
                }
                if (auto peeled = SolveShiftedOperand(vars, *input_expr, demanded, opts)) {
                    return Ok< SimplifyOutcome >(std::move(*peeled));
                }
            } else if (demanded == kFull && opts.demanded_recursion_depth < kMaxDemandedRecursionDepth) {
                const size_t in_nodes = ExprNodeCount(*input_expr);
                // Left-shift / even-constant product: `X * C` with `tz = countr_zero(C) > 0`
                // discards bits `W - tz .. W - 1` of `X`, so `X` only needs to agree on
                // `Bitmask(W - tz)`. Solve `X` under that mask when `X` contains a right shift.
                if (input_expr->kind == Expr::Kind::kMul && input_expr->children.size() == 2
                    && in_nodes <= kMaxPreSimplifyNodes)
                {
                    for (size_t side = 0; side < 2; ++side) {
                        if (input_expr->children[side]->kind == Expr::Kind::kConstant) {
                            const uint64_t cv = input_expr->children[side]->constant_val & kFull;
                            const Expr &other = *input_expr->children[1 - side];
                            if (cv != 0 && (cv & 1ULL) == 0 && ContainsType(other, Expr::Kind::kShr)) {
                                const uint32_t tz =
                                    static_cast< uint32_t >(std::countr_zero(cv));
                                if (tz > 0 && tz < opts.bitwidth) {
                                    const uint64_t op_mask = Bitmask(opts.bitwidth - tz);
                                    Options inner                  = opts;
                                    inner.demanded_mask            = op_mask;
                                    inner.evaluator                = Evaluator{};
                                    inner.demanded_recursion_depth = static_cast< uint8_t >(
                                        opts.demanded_recursion_depth + 1
                                    );
                                    auto op_sig = EvaluateBooleanSignature(
                                        other, static_cast< uint32_t >(vars.size()), opts.bitwidth
                                    );
                                    auto solved = Simplify(op_sig, vars, &other, inner);
                                    if (solved.has_value()
                                        && solved->kind == SimplifyOutcome::Kind::kSimplified
                                        && solved->expr != nullptr)
                                    {
                                        auto scaled = Expr::Mul(
                                            std::move(solved->expr), Expr::Constant(cv)
                                        );
                                        if (IsBetter(
                                                ComputeCost(*scaled).cost,
                                                ComputeCost(*input_expr).cost
                                            ))
                                        {
                                            if (auto ok = VerifiedOnMask(
                                                    vars, *input_expr, std::move(scaled),
                                                    std::move(solved->real_vars), kFull,
                                                    opts.bitwidth
                                                ))
                                            {
                                                return Ok< SimplifyOutcome >(std::move(*ok));
                                            }
                                        }
                                    }
                                }
                            }
                            break;
                        }
                    }
                }
                // At full width, only preempt `DetectRootLowBitMask` / `LiftShifts`
                // with `RewriteShiftIdentities` when a comparison-bearing carry-select
                // is present (RCR-1 cancellation) or when no root low-bit mask exists
                // (so `(expr & 0xFFFF)` still routes cleanly through `LiftShifts` first).
                if (!opts.skip_shift_identities && in_nodes <= kMaxPreSimplifyNodes
                    && (ContainsComparison(*input_expr)
                        || !DetectRootLowBitMask(*input_expr, opts.bitwidth).has_value()))
                {
                    bool strictly_reduced = false;
                    if (auto rewritten = RewriteShiftIdentities(
                            *input_expr, kFull, opts.bitwidth, &strictly_reduced
                        ))
                    {
                        bool pruned_rw     = false;
                        bool meaningful_rw = false;
                        if (auto pruned = PruneUndemandedBits(
                                *rewritten, kFull, opts.bitwidth, pruned_rw, meaningful_rw
                            );
                            pruned_rw && pruned != nullptr
                            && !ExprStructurallyEqual(*pruned, *rewritten))
                        {
                            if (meaningful_rw && ExprNodeCount(*pruned) < ExprNodeCount(*rewritten)) {
                                strictly_reduced = true;
                            }
                            rewritten = std::move(pruned);
                        }
                        auto real_vars                 = CompressToSupport(*rewritten, vars);
                        Options inner                  = opts;
                        inner.demanded_mask            = UINT64_MAX;
                        inner.evaluator                = Evaluator{};
                        inner.demanded_recursion_depth = static_cast< uint8_t >(opts.demanded_recursion_depth + 1);
                        inner.skip_shift_identities    = true;
                        auto inner_sig                 = EvaluateBooleanSignature(
                            *rewritten, static_cast< uint32_t >(real_vars.size()), opts.bitwidth
                        );
                        auto deeper = Simplify(inner_sig, real_vars, rewritten.get(), inner);
                        if (deeper.has_value()
                            && deeper->kind == SimplifyOutcome::Kind::kSimplified
                            && deeper->expr != nullptr)
                        {
                            bool pruned_d     = false;
                            bool meaningful_d = false;
                            if (auto pd = PruneUndemandedBits(
                                    *deeper->expr, kFull, opts.bitwidth, pruned_d, meaningful_d
                                );
                                pruned_d && pd != nullptr
                                && ExprNodeCount(*pd) < ExprNodeCount(*deeper->expr))
                            {
                                deeper->expr = std::move(pd);
                            }
                            if (auto ok = VerifiedOnMask(
                                    vars, *input_expr, std::move(deeper->expr),
                                    std::move(deeper->real_vars), kFull, opts.bitwidth
                                ))
                            {
                                return Ok< SimplifyOutcome >(std::move(*ok));
                            }
                        }
                        if (strictly_reduced && !ContainsComparison(*rewritten)
                            && IsBetter(ComputeCost(*rewritten).cost, ComputeCost(*input_expr).cost))
                        {
                            if (auto ok = VerifiedOnMask(
                                    vars, *input_expr, std::move(rewritten), std::move(real_vars),
                                    kFull, opts.bitwidth
                                ))
                            {
                                return Ok< SimplifyOutcome >(std::move(*ok));
                            }
                        }
                    }
                }
                // At full width, only preempt the main solvers when internal masks/shifts
                // genuinely annihilate a non-constant subexpression or merge/collapse
                // shifted-mask slices — and for comparison-bearing trees, only when live
                // variables are strictly dropped (e.g. `((eflags_or_chain_with_ctpop) >> 6) & 1`).
                if (!opts.skip_prune && in_nodes <= kMaxPreSimplifyNodes) {
                    bool pruned_any       = false;
                    bool meaningful_prune = false;
                    auto pruned           = PruneUndemandedBits(
                        *input_expr, kFull, opts.bitwidth, pruned_any, meaningful_prune
                    );
                    if (pruned_any && meaningful_prune && pruned != nullptr
                        && !ExprStructurallyEqual(*pruned, *input_expr)
                        && ExprNodeCount(*pruned) < in_nodes)
                    {
                        auto real_vars = CompressToSupport(*pruned, vars);
                        const bool minimal_cmp = IsMinimalComparisonForm(*pruned)
                            && (!ContainsComparison(*input_expr) || ExprNodeCount(*pruned) * 2 <= in_nodes);
                        if (real_vars.size() < vars.size() || !ContainsComparison(*pruned) || minimal_cmp) {
                            Options inner                  = opts;
                            inner.demanded_mask            = UINT64_MAX;
                            inner.evaluator                = Evaluator{};
                            inner.demanded_recursion_depth = static_cast< uint8_t >(opts.demanded_recursion_depth + 1);
                            inner.skip_prune               = true;
                            auto inner_sig                 = EvaluateBooleanSignature(
                                *pruned, static_cast< uint32_t >(real_vars.size()), opts.bitwidth
                            );
                            auto deeper = Simplify(inner_sig, real_vars, pruned.get(), inner);
                            if (deeper.has_value()
                                && deeper->kind == SimplifyOutcome::Kind::kSimplified
                                && deeper->expr != nullptr)
                            {
                                bool pruned_d     = false;
                                bool meaningful_d = false;
                                if (auto pd = PruneUndemandedBits(
                                        *deeper->expr, kFull, opts.bitwidth, pruned_d, meaningful_d
                                    );
                                    pruned_d && pd != nullptr
                                    && ExprNodeCount(*pd) < ExprNodeCount(*deeper->expr))
                                {
                                    deeper->expr = std::move(pd);
                                }
                                if (auto ok = VerifiedOnMask(
                                        vars, *input_expr, std::move(deeper->expr),
                                        std::move(deeper->real_vars), kFull, opts.bitwidth
                                    ))
                                {
                                    return Ok< SimplifyOutcome >(std::move(*ok));
                                }
                            }
                            if (real_vars.size() < vars.size() || minimal_cmp || ExprNodeCount(*pruned) <= 8
                                || ExprNodeCount(*pruned) * 2 <= in_nodes)
                            {
                                if (auto ok = VerifiedOnMask(
                                        vars, *input_expr, std::move(pruned), std::move(real_vars), kFull,
                                        opts.bitwidth
                                    ))
                                {
                                    return Ok< SimplifyOutcome >(std::move(*ok));
                                }
                            }
                        }
                    }
                }
            }
        }

        // Dynamic masking: if the root is (2^m - 1) & g and g contains
        // no right shifts, try solving g under bitwidth=m. Modular
        // arithmetic for {+, -, *, &, |, ^, ~} is homomorphic, so
        // (2^m - 1) & f(x)|_{bw=64} = f(x)|_{bw=m}.
        // A comparison is not: narrowed, it compares the low bits alone
        // (`x <u 300` would read as `x <u 44` at 8 bits), so a `g` holding
        // one is solved at full width.
        // The recursion is bounded because each accepted mask has
        // effective_width < current bitwidth, so a 64-bit root can
        // recurse only a handful of times before reaching 1 bit.
        if (input_expr != nullptr) {
            auto mask = DetectRootLowBitMask(*input_expr, opts.bitwidth);
            if (mask.has_value() && ContainsComparison(*mask->inner)) {
                mask.reset();
            }
            if (mask.has_value() && !ContainsType(*mask->inner, Expr::Kind::kShr)) {
                auto inner      = CloneExpr(*mask->inner);
                uint32_t eff_bw = mask->effective_width;
                auto inner_sig  = EvaluateBooleanSignature(
                    *inner, static_cast< uint32_t >(vars.size()), eff_bw
                );
                Options inner_opts       = opts;
                inner_opts.bitwidth      = eff_bw;
                // Narrow the caller's demanded bits onto the masked ring.
                inner_opts.demanded_mask =
                    opts.demanded_mask == UINT64_MAX ? UINT64_MAX : (opts.demanded_mask & Bitmask(eff_bw));
                // Clear so the recursive Simplify builds a fresh
                // evaluator from the inner expression at reduced
                // bitwidth.  Evaluator{} evaluates to false via
                // explicit operator bool().
                inner_opts.evaluator     = Evaluator{};
                auto result          = Simplify(inner_sig, vars, inner.get(), inner_opts);
                if (result.has_value() && result->kind == SimplifyOutcome::Kind::kSimplified) {
                    auto wrapped = Expr::BitwiseAnd(
                        std::move(result->expr), Expr::Constant(Bitmask(eff_bw))
                    );
                    auto eval  = Evaluator::FromExpr(*input_expr, opts.bitwidth);
                    auto check = internal::VerifyInOriginalSpace(
                        eval, vars, result->real_vars, *wrapped, opts.bitwidth
                    );
                    if (check.passed) {
                        result->expr       = std::move(wrapped);
                        result->sig_vector = EvaluateBooleanSignature(
                            *result->expr, static_cast< uint32_t >(result->real_vars.size()),
                            opts.bitwidth
                        );
                        result->verified = true;
                        return result;
                    }
                }
                // Mask reduction failed — fall through to full-width solve.
            } else if (mask.has_value()) {
                // The inner expression shifts, so its ring cannot be narrowed;
                // the bits the mask keeps are a demanded mask on it instead,
                // under which its shifts over sums can be lifted out.
                Options inner_opts       = opts;
                inner_opts.demanded_mask = UINT64_MAX;
                inner_opts.evaluator     = Evaluator{};
                const uint64_t kKept     = Bitmask(mask->effective_width) & opts.demanded_mask;
                if (kKept == 0) {
                    if (auto zero = VerifiedOnMask(
                            vars, *input_expr, Expr::Constant(0), {},
                            opts.demanded_mask & Bitmask(opts.bitwidth), opts.bitwidth
                        ))
                    {
                        return Ok< SimplifyOutcome >(std::move(*zero));
                    }
                }
                auto solved = kKept != 0
                    ? SolveUnderDemandedMask(vars, *mask->inner, kKept, inner_opts)
                    : std::nullopt;
                if (!solved && kKept != 0) {
                    solved = SolveShiftedOperand(vars, *mask->inner, kKept, inner_opts);
                }
                if (solved) {
                    auto wrapped = Expr::BitwiseAnd(std::move(solved->expr), Expr::Constant(kKept));
                    auto eval    = Evaluator::FromExpr(*input_expr, opts.bitwidth);
                    auto check   = internal::VerifyInOriginalSpace(
                        eval, vars, solved->real_vars, *wrapped, opts.bitwidth
                    );
                    if (check.passed) {
                        solved->expr       = std::move(wrapped);
                        solved->sig_vector = EvaluateBooleanSignature(
                            *solved->expr, static_cast< uint32_t >(solved->real_vars.size()),
                            opts.bitwidth
                        );
                        solved->verified = true;
                        return Ok< SimplifyOutcome >(std::move(*solved));
                    }
                }
            }
        }

        Options effective_opts = opts;
        if (input_expr != nullptr && !opts.evaluator) {
            effective_opts.evaluator = Evaluator::FromExpr(*input_expr, opts.bitwidth);
        }
        OrchestratorPolicy policy;
        policy.disabled_passes = DisabledPassMask(opts.enabled_families);
        OrchestratorContext context{
            .opts          = effective_opts,
            .original_vars = vars,
            .evaluator     = effective_opts.evaluator
                    ? std::optional< Evaluator >(
                      effective_opts.evaluator.WithTrace(EvaluatorTraceKind::kRoot)
                  )
                    : std::nullopt,
            .bitwidth      = opts.bitwidth,
            .run_metadata  = {},
            .input_sig     = sig,
        };

        // Open a probe baseline scope bound directly to `context.evaluator` so
        // repeated FullWidthCheckEval calls across techniques reuse baseline
        // adversarial/pre-probe evaluations.
        std::optional< FullWidthProbeScope > probe_scope;
        if (context.evaluator.has_value()) {
            probe_scope.emplace(
                *context.evaluator, static_cast< uint32_t >(vars.size()), opts.bitwidth
            );
        }

        Worklist worklist;
        OrchestratorTelemetry telemetry;

        // Cost of the raw input, computed once and reused by every return path
        // (the blow-up gate in ToSimplifyOutcome and the exhaustion fallbacks).
        // Absent when there is no input AST (sig-only path).
        const std::optional< ExprCost > input_cost = input_expr
            ? std::optional< ExprCost >(ComputeCost(*input_expr).cost)
            : std::nullopt;
        context.input_cost = input_cost;

        // Seeding
        if (input_expr == nullptr) {
            auto seed_result = SeedNoAst(sig, vars, context, worklist);
            if (!seed_result.has_value()) {
                return std::unexpected(seed_result.error());
            }
            if (seed_result.value().has_value()) {
                return Ok(ToSimplifyOutcome(
                    std::move(*seed_result.value()), input_expr, telemetry, context.bitwidth,
                    input_cost
                ));
            }
        } else {
            auto seed_result = SeedWithAst(*input_expr, context, worklist);
            if (!seed_result.has_value()) {
                return std::unexpected(seed_result.error());
            }
            if (seed_result.value().has_value()) {
                return Ok(ToSimplifyOutcome(
                    std::move(*seed_result.value()), input_expr, telemetry, context.bitwidth,
                    input_cost
                ));
            }
        }

        // Build registry lookup map
        const auto &registry = GetPassRegistry();
        absl::flat_hash_map< PassId, const PassDescriptor * > registry_map;
        for (const auto &desc : registry) {
            registry_map[desc.id] = &desc;
        }
        PassAttemptCache cache;
        uint32_t expansions    = 0;
        uint32_t verifications = 0;
        std::optional< UnsupportedCandidate > best_unsupported;
        // Strongest structural-transform terminal observed across
        // all lineages. Survives best_unsupported replacements.
        std::optional< TransformTerminalSignal > strongest_transform_terminal;
        auto make_unsupported_candidate = [](const WorkItem &work) -> UnsupportedCandidate {
            return UnsupportedCandidate{
                .metadata           = work.metadata,
                .depth              = work.depth,
                .rewrite_gen        = work.rewrite_gen,
                .history_size       = static_cast< uint32_t >(work.history.size()),
                .last_pass          = work.history.empty() ? PassId{} : work.history.back(),
                .is_candidate_state = std::holds_alternative< CandidatePayload >(work.payload),
            };
        };

        // Main loop
        while (!worklist.Empty() && expansions < policy.max_expansions) {
            auto item = worklist.Pop();
            ++expansions;
            telemetry.total_expansions  = expansions;
            telemetry.max_depth_reached = std::max(telemetry.max_depth_reached, item.depth);

            // Track best unsupported
            bool current_was_best_snapshot = false;
            auto current                   = make_unsupported_candidate(item);
            if (!best_unsupported || UnsupportedRankBetter(current, *best_unsupported)) {
                best_unsupported          = current;
                current_was_best_snapshot = true;
            }
            auto refresh_best_unsupported = [&]() {
                auto refreshed = make_unsupported_candidate(item);
                if (current_was_best_snapshot || !best_unsupported
                    || UnsupportedRankBetter(refreshed, *best_unsupported))
                {
                    best_unsupported = std::move(refreshed);
                }
            };
            // Promote lineage-local terminal to loop-level tracker
            if (item.metadata.structural_transform_terminal) {
                auto &sig  = *item.metadata.structural_transform_terminal;
                auto trank = [](ReasonCategory c) -> int {
                    if (c == ReasonCategory::kVerifyFailed) {
                        return 2;
                    }
                    if (c == ReasonCategory::kRepresentationGap) {
                        return 1;
                    }
                    return 0;
                };
                if (!strongest_transform_terminal
                    || trank(sig.category) > trank(strongest_transform_terminal->category))
                {
                    strongest_transform_terminal = sig;
                }
            }

            // Candidate acceptance: verified candidates are immediately
            // returned (top-level) or submitted into their owning group
            // (lifted/grouped lineages).
            if (auto *cand = std::get_if< CandidatePayload >(&item.payload)) {
                if (!cand->needs_original_space_verification) {
                    auto normalized_expr =
                        NormalizeLateCandidateExpr(CloneExpr(*cand->expr), context.bitwidth);
                    auto normalized_cost = ComputeCost(*normalized_expr).cost;

                    // Stamp transform_produced_candidate if any rewrite
                    // pass is in this candidate's lineage.
                    for (auto h : item.history) {
                        if (h == PassId::kOperandSimplify
                            || h == PassId::kProductIdentityCollapse
                            || h == PassId::kXorLowering)
                        {
                            item.metadata.transform_produced_candidate = true;
                            break;
                        }
                    }

                    // Grouped candidates: submit into owning group
                    // so that the group's continuation can recombine.
                    if (item.group_id.has_value()) {
                        SubmitCandidate(
                            context.competition_groups, *item.group_id,
                            CandidateRecord{
                                .expr                              = std::move(normalized_expr),
                                .cost                              = normalized_cost,
                                .verification                      = item.metadata.verification,
                                .real_vars                         = cand->real_vars,
                                .source_pass                       = cand->producing_pass,
                                .needs_original_space_verification = false,
                                .sig_vector                        = item.metadata.sig_vector,
                            }
                        );
                        auto resolved =
                            ReleaseHandle(context.competition_groups, *item.group_id);
                        if (resolved.has_value()) {
                            worklist.Push(std::move(*resolved));
                        }
                        continue;
                    }

                    // The answer is checked against the input itself, in the
                    // input's variables, before it is given. A candidate is
                    // marked verified by the pass that produced it, and that
                    // pass checks it against the problem *it* was given -
                    // which for a residual solved after a variable was
                    // dropped is the input with that variable fixed: one that
                    // is spurious on {0,1} but not at full width. Six QSynth
                    // expressions came back "verified" and wrong on almost
                    // every input that way, one of them dropping a variable
                    // altogether (`c & -c`). The probe count is the final
                    // answer's: one of the six was wrong on 7% of inputs.
                    if (context.evaluator.has_value()) {
                        const auto answer = internal::VerifyInOriginalSpace(
                            *context.evaluator, context.original_vars, cand->real_vars,
                            *normalized_expr, context.bitwidth, kFinalAnswerProbeCount
                        );
                        if (!answer.passed) {
                            item.metadata.candidate_failed_verification = true;
                            refresh_best_unsupported();
                            continue;
                        }
                    }

                    telemetry.queue_high_water =
                        static_cast< uint32_t >(worklist.HighWaterMark());
                    return Ok(ToSimplifyOutcome(
                        OrchestratorResult{
                            .outcome = PassOutcome::Success(
                                std::move(normalized_expr), cand->real_vars,
                                item.metadata.verification
                            ),
                            .metadata     = std::move(item.metadata),
                            .run_metadata = context.run_metadata,
                        },
                        input_expr, telemetry, context.bitwidth, input_cost
                    ));
                }
            }

            // Select one pass
            //
            // Disabled families are folded into the item's attempted set rather
            // than checked separately, so every table in SelectNextPass skips
            // them by the rule it already has. Safe against the prerequisite
            // check there because the only prerequisite in the tables is
            // kExtractProductCore, which belongs to no disableable family (a
            // static_assert beside DisabledPassMask holds that).
            item.attempted_mask |= policy.disabled_passes;
            auto fp              = ComputeFingerprint(item, context.bitwidth);
            auto pass_id         = SelectNextPass(item, policy, verifications, cache, &fp);
            if (!pass_id) {
                if (item.group_id.has_value()) {
                    auto resolved = ReleaseHandle(context.competition_groups, *item.group_id);
                    if (resolved.has_value()) {
                        worklist.Push(std::move(*resolved));
                    }
                }
                continue;
            }

            // Record pre-attempt pass
            item.attempted_mask |= Bit(*pass_id);
            COBRA_TRACE(
                "Orchestrator", "pass={} kind={} depth={} mask={:#x}",
                static_cast< int >(*pass_id), static_cast< int >(GetStateKind(item.payload)),
                item.depth, item.attempted_mask
            );

            // Run the pass
            auto it = registry_map.find(*pass_id);
            if (it == registry_map.end()) {
                continue;
            }
            telemetry.passes_attempted.push_back(*pass_id);
            auto result = [&]() {
                COBRA_ZONE_N("RunPass");
                COBRA_ZONE_VALUE(static_cast< int64_t >(*pass_id));
                return it->second->run(item, context);
            }();
            if (*pass_id == PassId::kVerifyCandidate) {
                ++verifications;
                telemetry.candidates_verified = verifications;
            }
            if (!result.has_value()) {
                return std::unexpected(result.error());
            }
            cache.Record(fp, *pass_id);

            auto &pr = result.value();
            COBRA_TRACE(
                "Orchestrator", "  → decision={} children={} disp={}",
                static_cast< int >(pr.decision), pr.next.size(),
                static_cast< int >(pr.disposition)
            );
            if (pr.decision == PassDecision::kAdvance
                || pr.decision == PassDecision::kSolvedCandidate)
            {
                // When lifting produces a skeleton, grant extra budget
                // so the compact outer problem gets a fair exploration
                // window instead of starving on the parent's depleted
                // expansion counter.
                if ((*pass_id == PassId::kLiftRepeatedSubexpressions
                     || *pass_id == PassId::kLiftArithmeticAtoms)
                    && !pr.next.empty())
                {
                    policy.max_expansions += std::min< uint32_t >(policy.max_expansions / 4, 64U);
                }
                for (auto &next : pr.next) {
                    next.depth = item.depth + 1;
                    next.history.push_back(*pass_id);
                    worklist.Push(std::move(next));
                }
                if (pr.disposition == ItemDisposition::kRetainCurrent) {
                    item.depth = item.depth + 2;
                    worklist.Push(std::move(item));
                }
                // CONTRACT (handle transfer on kConsumeCurrent + advance):
                // Passes that return kAdvance / kSolvedCandidate +
                // kConsumeCurrent on an item with item.group_id MUST
                // transfer the handle. Three patterns are valid:
                //   1. A child in pr.next inherits item.group_id
                //      (e.g., RunClassifyAst). The child's lifecycle
                //      eventually releases.
                //   2. The pass stores item.group_id in a JoinState
                //      (e.g., RunOperandSimplify, RunProductIdentity-
                //      Collapse) so the matching Resolve* releases it.
                //   3. The pass acquires a fresh handle on item.group_id
                //      and stores it in a continuation, with the matching
                //      resolver releasing.
                // The main loop deliberately does NOT release here
                // because doing so would break (1)–(3). Any new pass
                // emitting kConsumeCurrent on a grouped item without
                // one of these patterns LEAKS the parent group's
                // handle, wedging that group permanently. The
                // kBlocked/kNoProgress branch below DOES release
                // because it has no transfer mechanism.
            } else {
                // kBlocked / kNoProgress
                if (!pr.reason.top.message.empty()) {
                    item.metadata.last_failure = pr.reason;
                }
                // Accumulate technique failure into owning competition group
                // so no-winner resolution produces deterministic diagnostics.
                if (item.group_id.has_value() && !pr.reason.top.message.empty()) {
                    auto git = context.competition_groups.find(*item.group_id);
                    if (git != context.competition_groups.end()) {
                        git->second.technique_failures.push_back(pr.reason);
                    }
                }
                // XOR lowering terminal attribution (lineage-local)
                if (*pass_id == PassId::kXorLowering) {
                    auto cat = pr.reason.top.code.category;
                    item.metadata.structural_transform_terminal =
                        TransformTerminalSignal{ *pass_id, cat };
                    if (cat == ReasonCategory::kRepresentationGap) {
                        item.metadata.transform_produced_candidate = true;
                    } else if (cat == ReasonCategory::kVerifyFailed) {
                        item.metadata.transform_produced_candidate  = true;
                        item.metadata.candidate_failed_verification = true;
                    }
                }
                // Verify failure after XOR lowering (lineage-local)
                if (*pass_id == PassId::kVerifyCandidate
                    && pr.reason.top.code.category == ReasonCategory::kVerifyFailed)
                {
                    for (auto h : item.history) {
                        if (h == PassId::kXorLowering) {
                            item.metadata.structural_transform_terminal =
                                TransformTerminalSignal{ PassId::kXorLowering,
                                                         ReasonCategory::kVerifyFailed };
                            item.metadata.transform_produced_candidate  = true;
                            item.metadata.candidate_failed_verification = true;
                            break;
                        }
                    }
                }
                // Accumulate decomposition cause chain
                if (IsDecompositionFamilyPass(*pass_id)) {
                    item.metadata.decomposition_causes.push_back(pr.reason.top);
                    for (const auto &c : pr.reason.causes) {
                        item.metadata.decomposition_causes.push_back(c);
                    }
                }
                // Populate reason_code for consumed semilinear passes
                if (IsSemilinearPass(*pass_id)
                    && pr.reason.top.code.category != ReasonCategory::kNone)
                {
                    item.metadata.reason_code = pr.reason.top.code;
                }
                refresh_best_unsupported();
                // Requeue if retained OR not-applicable (pass said "skip
                // me" — the item should survive for subsequent passes).
                if (pr.disposition == ItemDisposition::kRetainCurrent
                    || pr.decision == PassDecision::kNotApplicable)
                {
                    worklist.Push(std::move(item));
                } else if (item.group_id.has_value()) {
                    // Item consumed — release its group handle so the
                    // competition group can eventually resolve.
                    auto resolved = ReleaseHandle(context.competition_groups, *item.group_id);
                    if (resolved.has_value()) {
                        worklist.Push(std::move(*resolved));
                    }
                }
            }
        }

        // Exhaustion: build the final unsupported result
        ReasonDetail exhaustion_reason;
        if (best_unsupported && !best_unsupported->metadata.last_failure.top.message.empty()) {
            exhaustion_reason = best_unsupported->metadata.last_failure;
        } else {
            exhaustion_reason = ReasonDetail{
                .top = { .code    = { ReasonCategory::kSearchExhausted,
                                      ReasonDomain::kOrchestrator },
                        .message = "Worklist exhausted" },
            };
        }

        ItemMetadata final_meta =
            best_unsupported ? std::move(best_unsupported->metadata) : ItemMetadata{};

        // Derive structural-transform terminal reason code from
        // lineage-local metadata instead of the old loop-global variable.
        bool used_folded_ast_exploration =
            IsFoldedAstExplorationCandidate(context.run_metadata.input_classification.flags)
            || final_meta.structural_transform_rounds > 0
            || final_meta.transform_produced_candidate
            || strongest_transform_terminal.has_value();

        if (used_folded_ast_exploration && !final_meta.reason_code.has_value()) {
            if (strongest_transform_terminal) {
                auto cat = strongest_transform_terminal->category;
                final_meta.reason_code =
                    ReasonCode{ cat, ReasonDomain::kStructuralTransform, 0 };
                if (cat == ReasonCategory::kVerifyFailed) {
                    final_meta.candidate_failed_verification = true;
                    final_meta.transform_produced_candidate  = true;
                } else if (cat == ReasonCategory::kRepresentationGap) {
                    final_meta.transform_produced_candidate = true;
                }
            }
        }

        // Propagate reason_code from the last failure if not already set
        if (!final_meta.reason_code.has_value()
            && exhaustion_reason.top.code.category != ReasonCategory::kNone)
        {
            final_meta.reason_code = exhaustion_reason.top.code;
        }

        // Propagate accumulated decomposition cause chain
        if (final_meta.cause_chain.empty() && !final_meta.decomposition_causes.empty()) {
            final_meta.cause_chain = std::move(final_meta.decomposition_causes);
        }
        // For non-exploration inputs, propagate semilinear failure
        // as the cause chain (matching legacy behavior where the
        // supported pipeline's verification failure includes the
        // semilinear pipeline's failure reason).
        if (final_meta.cause_chain.empty()
            && !IsFoldedAstExplorationCandidate(context.run_metadata.input_classification.flags)
            && context.run_metadata.semilinear_failure.has_value())
        {
            const auto &sf = *context.run_metadata.semilinear_failure;
            final_meta.cause_chain.push_back(sf.top);
            for (const auto &c : sf.causes) {
                final_meta.cause_chain.push_back(c);
            }
        }
        // Fallback: collect cause chain from exhaustion reason
        if (final_meta.cause_chain.empty() && !exhaustion_reason.causes.empty()) {
            final_meta.cause_chain = exhaustion_reason.causes;
        }

        telemetry.queue_high_water = static_cast< uint32_t >(worklist.HighWaterMark());

        // Exhaustion fallback: cancel structurally-repeated XOR operands in the
        // raw input (T ^ T == 0, an EXACT identity at every bit width). When the
        // survivors have a degenerate {0,1} signature, no signature/decomposition
        // pass re-emits them, so the worklist exhausts even though the input
        // collapses. Because this is exact (not a full-width approximation) the
        // result is provably equivalent and sound to return directly. Fire only
        // when it actually cancelled something and the result is strictly
        // cheaper; the full-width check is defense in depth, not the proof.
        if (input_expr != nullptr && context.evaluator
            && ContainsType(*input_expr, Expr::Kind::kXor))
        {
            auto xor_peel = SimplifyXorChains(CloneExpr(*input_expr), context.bitwidth);
            if (!ExprStructurallyEqual(*xor_peel, *input_expr)
                && IsBetter(ComputeCost(*xor_peel).cost, *input_cost))
            {
                const auto num_vars = static_cast< uint32_t >(vars.size());
                auto check          = FullWidthCheckEval(
                    *context.evaluator, num_vars, *xor_peel, context.bitwidth
                );
                if (check.passed) {
                    // This is a genuine (exact) simplification, not the
                    // exhaustion failure final_meta was built to describe. Drop
                    // the stale failure lineage so the kSimplified result does
                    // not report a search-exhausted reason or cause chain.
                    final_meta.reason_code.reset();
                    final_meta.cause_chain.clear();
                    final_meta.candidate_failed_verification = false;
                    return Ok(ToSimplifyOutcome(
                        OrchestratorResult{
                            .outcome = PassOutcome::Success(
                                std::move(xor_peel), vars, VerificationState::kVerified
                            ),
                            .metadata     = std::move(final_meta),
                            .run_metadata = context.run_metadata,
                        },
                        input_expr, telemetry, context.bitwidth, input_cost
                    ));
                }
            }
        }

        // Exhaustion fallback: prune undemanded bits and merge disjoint shifted-mask
        // slices at full width when normal solving exhausted on a comparison-free tree.
        if (input_expr != nullptr && !ContainsComparison(*input_expr)) {
            const uint64_t kFull  = Bitmask(opts.bitwidth);
            bool pruned_any       = false;
            bool meaningful_prune = false;
            auto pruned           = PruneUndemandedBits(
                *input_expr, kFull, opts.bitwidth, pruned_any, meaningful_prune
            );
            if (pruned_any && meaningful_prune && pruned != nullptr
                && !ExprStructurallyEqual(*pruned, *input_expr)
                && ExprNodeCount(*pruned) < ExprNodeCount(*input_expr))
            {
                auto real_vars = CompressToSupport(*pruned, vars);
                if (real_vars.size() < vars.size() || ExprNodeCount(*pruned) <= 8
                    || ExprNodeCount(*pruned) * 2 <= ExprNodeCount(*input_expr))
                {
                    if (auto ok = VerifiedOnMask(
                            vars, *input_expr, std::move(pruned), std::move(real_vars), kFull,
                            opts.bitwidth
                        ))
                    {
                        return Ok< SimplifyOutcome >(std::move(*ok));
                    }
                }
            }
        }

        return Ok(ToSimplifyOutcome(
            OrchestratorResult{
                .outcome      = PassOutcome::Blocked(std::move(exhaustion_reason)),
                .metadata     = std::move(final_meta),
                .run_metadata = context.run_metadata,
            },
            input_expr, telemetry, context.bitwidth, input_cost
        ));
    }
    } // namespace

} // namespace cobra
