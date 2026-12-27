#include "cobra/core/SelfCheck.h"
#include "cobra/core/BitWidth.h"
#include "cobra/core/Expr.h"
#include "cobra/core/ExprUtils.h"
#include "cobra/core/MaskedAtomReconstructor.h"
#include "cobra/core/SemilinearIR.h"
#include "cobra/core/SemilinearNormalizer.h"
#include "cobra/core/SignatureChecker.h"
#include "cobra/core/Trace.h"
#include <algorithm>
#include <cstdint>
#include <ios>
#include <random>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

namespace cobra {

    namespace {

        struct ExactTerm
        {
            const Expr *atom = nullptr;
            uint64_t coeff   = 0;
        };

        std::vector< ExactTerm > BuildExactTerms(const SemilinearIR &ir, uint64_t mask) {
            std::vector< ExactTerm > result;
            std::unordered_multimap< AtomKey, size_t > index;
            for (const auto &term : ir.terms) {
                const auto &entry = ir.atom_table[term.atom_id];
                if (entry.original_subtree == nullptr) {
                    continue;
                }
                const auto range  = index.equal_range(entry.key);
                size_t slot       = result.size();
                for (auto it = range.first; it != range.second; ++it) {
                    if (ExprStructurallyEqual(*result[it->second].atom, *entry.original_subtree)) {
                        slot = it->second;
                        break;
                    }
                }
                if (slot == result.size()) {
                    result.push_back(ExactTerm{ entry.original_subtree.get(), term.coeff & mask });
                    index.emplace(entry.key, slot);
                } else {
                    result[slot].coeff = (result[slot].coeff + term.coeff) & mask;
                }
            }
            std::erase_if(result, [](const ExactTerm &t) { return t.coeff == 0; });
            return result;
        }

        bool StructurallyExactMatch(
            const SemilinearIR &original_ir, const SemilinearIR &re, uint64_t mask
        ) {
            if ((original_ir.constant & mask) != (re.constant & mask)) {
                return false;
            }
            const auto orig_terms = BuildExactTerms(original_ir, mask);
            const auto re_terms   = BuildExactTerms(re, mask);
            if (orig_terms.size() != re_terms.size()) {
                return false;
            }
            std::vector< bool > matched(re_terms.size(), false);
            for (const auto &ot : orig_terms) {
                bool found = false;
                for (size_t i = 0; i < re_terms.size(); ++i) {
                    if (!matched[i] && re_terms[i].coeff == ot.coeff
                        && ExprStructurallyEqual(*ot.atom, *re_terms[i].atom))
                    {
                        matched[i] = true;
                        found      = true;
                        break;
                    }
                }
                if (!found) {
                    return false;
                }
            }
            return true;
        }

        bool AgreesOnProbes(
            const Expr &lhs, const Expr &rhs, size_t num_vars, uint32_t bitwidth
        ) {
            const uint64_t mask = Bitmask(bitwidth);
            std::vector< uint64_t > vals(num_vars, 0);
            const size_t bool_vars = std::min< size_t >(num_vars, 4);
            const size_t bool_rows = size_t{ 1 } << bool_vars;
            for (size_t r = 0; r < bool_rows; ++r) {
                for (size_t i = 0; i < num_vars; ++i) {
                    vals[i] = (i < bool_vars && ((r >> i) & 1U) != 0) ? 1ULL : 0ULL;
                }
                if (EvalExpr(lhs, vals, bitwidth) != EvalExpr(rhs, vals, bitwidth)) {
                    return false;
                }
            }
            std::mt19937_64 rng(0x5E1FC4ECULL ^ bitwidth ^ (num_vars << 8));
            for (size_t p = 0; p < 16; ++p) {
                for (size_t i = 0; i < num_vars; ++i) {
                    vals[i] = rng() & mask;
                }
                if (EvalExpr(lhs, vals, bitwidth) != EvalExpr(rhs, vals, bitwidth)) {
                    return false;
                }
            }
            return true;
        }

    } // namespace

    SelfCheckResult SelfCheckSemilinear(
        const SemilinearIR &original_ir, const Expr &reconstructed,
        const std::vector< std::string > &vars, uint32_t bitwidth
    ) {
        COBRA_TRACE(
            "SelfCheck", "SelfCheckSemilinear: vars={} bitwidth={}", vars.size(), bitwidth
        );
        auto re_result = NormalizeToSemilinear(reconstructed, vars, bitwidth);
        if (!re_result.has_value()) {
            return { .passed = false,
                     .mismatch_detail =
                         "re-normalization failed: " + re_result.error().message };
        }
        const SemilinearIR &re = re_result.value();
        const uint64_t kMask   = Bitmask(bitwidth);

        if (StructurallyExactMatch(original_ir, re, kMask)) {
            return SelfCheckResult{ .passed = true, .mismatch_detail = "" };
        }

        // SimplifyStructure may algebraically transform atoms (e.g. De Morgan,
        // complement pairs, constant folds) so syntactic atoms differ while semantics
        // match identically. Verify semantic equivalence directly against the
        // pre-simplification IR on boolean + full-width probes.
        auto original_expr = ReconstructMaskedAtoms(original_ir, {});
        if (original_expr && AgreesOnProbes(*original_expr, reconstructed, vars.size(), bitwidth)) {
            return SelfCheckResult{ .passed = true, .mismatch_detail = "" };
        }

        std::ostringstream oss;
        oss << "semantic mismatch between original IR and reconstructed expression (bitwidth="
            << bitwidth << ")";
        return { .passed = false, .mismatch_detail = oss.str() };
    }

} // namespace cobra
