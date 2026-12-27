#include "cobra/core/SubtermReading.h"

#include "cobra/core/BitWidth.h"
#include "cobra/core/CompiledExpr.h"
#include "cobra/core/ExprCost.h"
#include "cobra/core/ExprUtils.h"
#include "cobra/core/SignatureChecker.h"
#include "cobra/core/SignatureEval.h"

#include <algorithm>
#include <array>
#include <optional>
#include <random>
#include <unordered_map>
#include <vector>

namespace cobra {

    namespace {

        // How many subterms are tried alone, how many of them in pairs, and on how many inputs.
        constexpr size_t kMaxSubterms = 64;
        constexpr size_t kMaxPairedSubterms = 24;
        constexpr size_t kProbes = 64;

        // Whether `expr` is an arithmetic atom or a masked/known-bits leaf or arithmetic
        // subterm (`x & M`, `x | M`, `(x & M) * C`). Including masked leaves/subterms lets
        // subterm reading pair `x & mask` directly with `0x55555555 * (x & mask)` even when
        // `LeafBits` embedded the mask as `kAnd(kVariable, kConstant)`.
        bool IsSubtermCandidate(const Expr &expr) {
            switch (expr.kind) {
                case Expr::Kind::kVariable:
                case Expr::Kind::kAdd:
                case Expr::Kind::kMul:
                case Expr::Kind::kNeg:
                case Expr::Kind::kShr:
                    return true;
                case Expr::Kind::kAnd:
                case Expr::Kind::kOr:
                    if (expr.children.size() == 2) {
                        const bool c0 = expr.children[0]->kind == Expr::Kind::kConstant;
                        const bool c1 = expr.children[1]->kind == Expr::Kind::kConstant;
                        if (c0 != c1) {
                            const auto &other = *expr.children[c0 ? 1 : 0];
                            return other.kind == Expr::Kind::kVariable || other.kind == Expr::Kind::kAdd
                                || other.kind == Expr::Kind::kMul || other.kind == Expr::Kind::kNeg
                                || other.kind == Expr::Kind::kShr;
                        }
                    }
                    return false;
                default:
                    return false;
            }
        }

        // Single bottom-up O(N) pass collecting distinct subterms with exact sizes
        // and structural hashes (avoiding O(N^2) recursive NodeCount + std::hash<Expr>).
        std::vector< const Expr * > CollectSubterms(const Expr &root) {
            struct SubtermInfo
            {
                const Expr *node;
                size_t size;
            };
            std::vector< SubtermInfo > sized;
            std::unordered_map< size_t, std::vector< const Expr * > > by_hash;
            const auto walk = [&](auto &&self, const Expr &node) -> std::pair< size_t, size_t > {
                size_t sz = 1;
                size_t h  = static_cast< size_t >(node.kind) * 0x9E3779B97F4A7C15ULL;
                if (node.kind == Expr::Kind::kConstant || node.kind == Expr::Kind::kShr) {
                    h ^= static_cast< size_t >(node.constant_val) + 0x9E3779B97F4A7C15ULL
                        + (h << 6) + (h >> 2);
                } else if (node.kind == Expr::Kind::kVariable) {
                    h ^= static_cast< size_t >(node.var_index) + 0x9E3779B97F4A7C15ULL
                        + (h << 6) + (h >> 2);
                }
                for (const auto &child : node.children) {
                    const auto [csz, ch] = self(self, *child);
                    sz += csz;
                    h ^= ch + 0x9E3779B97F4A7C15ULL + (h << 6) + (h >> 2);
                }
                if (&node != &root && IsSubtermCandidate(node)) {
                    auto &bucket = by_hash[h];
                    if (std::none_of(bucket.begin(), bucket.end(), [&](const Expr *seen) {
                            return ExprStructurallyEqual(*seen, node);
                        }))
                    {
                        bucket.push_back(&node);
                        sized.push_back({ &node, sz });
                    }
                }
                return { sz, h };
            };
            walk(walk, root);
            std::stable_sort(sized.begin(), sized.end(), [](const auto &lhs, const auto &rhs) {
                return lhs.size > rhs.size;
            });
            std::vector< const Expr * > found;
            const size_t limit = std::min(sized.size(), kMaxSubterms);
            found.reserve(limit);
            for (size_t i = 0; i < limit; ++i) {
                found.push_back(sized[i].node);
            }
            return found;
        }

        // Word-parallel 64-bit unary truth-table extraction: checks all `bitwidth`
        // bits simultaneously in 6 bitwise ops per probe instead of a 64-step inner loop.
        struct UnaryBitTable
        {
            uint64_t kept    = 0;
            uint64_t flipped = 0;
        };

        std::optional< UnaryBitTable > BitTableUnary(
            const std::vector< uint64_t > &roots, const std::vector< uint64_t > &vals, uint64_t mask
        ) {
            uint64_t s0_0 = 0, s0_1 = 0, s1_0 = 0, s1_1 = 0;
            for (size_t probe = 0; probe < roots.size(); ++probe) {
                const uint64_t r  = roots[probe];
                const uint64_t a  = vals[probe];
                const uint64_t na = ~a;
                const uint64_t nr = ~r;
                s0_0 |= na & nr;
                s0_1 |= na & r;
                s1_0 |= a & nr;
                s1_1 |= a & r;
                if (((s0_0 & s0_1) | (s1_0 & s1_1)) & mask) {
                    return std::nullopt;
                }
            }
            const uint64_t seen0 = s0_0 | s0_1;
            const uint64_t seen1 = s1_0 | s1_1;
            // Exact identity / bitwise-NOT match on every probe: NEVER clamp bits whose
            // single observed value happened to be constant across the 64 random probes
            // into spurious `& kept ^ flipped` masks (which are both larger and false on
            // rare edge inputs where the high bit flips).
            if (((s0_1 | s1_0) & mask) == 0) {
                return UnaryBitTable{ .kept = mask, .flipped = 0 };
            }
            if (((s0_0 | s1_1) & mask) == 0) {
                return UnaryBitTable{ .kept = mask, .flipped = mask };
            }
            // A bit varies with `a` iff both a=0 and a=1 were seen with opposite root bits.
            const uint64_t varies = ((s0_0 & s1_1) | (s0_1 & s1_0)) & mask;
            // Bits where only one value of `a` was observed across the probes: if every
            // observed probe agreed with pass-through (`r == a`), keep `a`'s bit rather than
            // hallucinating a constant bit mask on sparse high bits.
            const uint64_t unobs = (~(seen0 & seen1)) & (seen0 | seen1) & mask;
            const uint64_t unobs_passthrough = unobs & (~(s0_1 | s1_0)) & mask;
            const uint64_t kept = (varies | unobs_passthrough) & mask;
            const uint64_t const_one = (s0_1 | s1_1) & (~kept) & (seen0 | seen1) & mask;
            const uint64_t flipped = ((s0_1 & varies) | const_one) & mask;
            return UnaryBitTable{ .kept = kept, .flipped = flipped };
        }

        // Word-parallel 64-bit binary truth-table extraction for two subterms.
        // Also detects when a single uniform 2-variable Boolean operation fits every
        // observed bit position (avoiding hallucinated high-bit constant masks on sparse bits).
        struct BinaryBitTable
        {
            std::array< uint64_t, 4 > sets{};
            std::optional< uint8_t > uniform_tt;
        };

        std::optional< BinaryBitTable > BitTableBinary(
            const std::vector< uint64_t > &roots, const std::vector< uint64_t > &va,
            const std::vector< uint64_t > &vb, uint64_t mask
        ) {
            uint64_t c00_0 = 0, c00_1 = 0;
            uint64_t c10_0 = 0, c10_1 = 0;
            uint64_t c01_0 = 0, c01_1 = 0;
            uint64_t c11_0 = 0, c11_1 = 0;
            for (size_t probe = 0; probe < roots.size(); ++probe) {
                const uint64_t r  = roots[probe];
                const uint64_t nr = ~r;
                const uint64_t a  = va[probe];
                const uint64_t na = ~a;
                const uint64_t b  = vb[probe];
                const uint64_t nb = ~b;
                const uint64_t m00 = na & nb;
                const uint64_t m10 = a & nb;
                const uint64_t m01 = na & b;
                const uint64_t m11 = a & b;
                c00_0 |= m00 & nr;
                c00_1 |= m00 & r;
                c10_0 |= m10 & nr;
                c10_1 |= m10 & r;
                c01_0 |= m01 & nr;
                c01_1 |= m01 & r;
                c11_0 |= m11 & nr;
                c11_1 |= m11 & r;
                if (((c00_0 & c00_1) | (c10_0 & c10_1) | (c01_0 & c01_1) | (c11_0 & c11_1)) & mask) {
                    return std::nullopt;
                }
            }
            BinaryBitTable out;
            out.sets = { c00_1 & mask, c10_1 & mask, c01_1 & mask, c11_1 & mask };
            // Prefer the simplest uniform 2-variable Boolean op that matches every probe bit.
            static constexpr uint8_t kUniformOrder[] = {
                0x8, // a & b
                0xE, // a | b
                0x6, // a ^ b
                0x2, // a & ~b
                0x4, // ~a & b
                0x9, // ~(a ^ b)
                0x7, // ~(a & b)
                0x1, // ~(a | b)
                0xB, // a | ~b
                0xD, // ~a | b
            };
            const uint64_t z0[4] = { c00_0 & mask, c10_0 & mask, c01_0 & mask, c11_0 & mask };
            const uint64_t o1[4] = { c00_1 & mask, c10_1 & mask, c01_1 & mask, c11_1 & mask };
            for (const uint8_t tt : kUniformOrder) {
                bool ok = true;
                for (unsigned row = 0; row < 4; ++row) {
                    if (((tt >> row) & 1u) != 0 ? (z0[row] != 0) : (o1[row] != 0)) {
                        ok = false;
                        break;
                    }
                }
                if (ok) {
                    out.uniform_tt = tt;
                    break;
                }
            }
            return out;
        }

        std::unique_ptr< Expr > BuildUniformBinary(uint8_t tt, const Expr &a_expr, const Expr &b_expr) {
            auto a = CloneExpr(a_expr);
            auto b = CloneExpr(b_expr);
            switch (tt) {
                case 0x8: return Expr::BitwiseAnd(std::move(a), std::move(b));
                case 0xE: return Expr::BitwiseOr(std::move(a), std::move(b));
                case 0x6: return Expr::BitwiseXor(std::move(a), std::move(b));
                case 0x2: return Expr::BitwiseAnd(std::move(a), Expr::BitwiseNot(std::move(b)));
                case 0x4: return Expr::BitwiseAnd(Expr::BitwiseNot(std::move(a)), std::move(b));
                case 0x9: return Expr::BitwiseNot(Expr::BitwiseXor(std::move(a), std::move(b)));
                case 0x7: return Expr::BitwiseNot(Expr::BitwiseAnd(std::move(a), std::move(b)));
                case 0x1: return Expr::BitwiseNot(Expr::BitwiseOr(std::move(a), std::move(b)));
                case 0xB: return Expr::BitwiseOr(std::move(a), Expr::BitwiseNot(std::move(b)));
                case 0xD: return Expr::BitwiseOr(Expr::BitwiseNot(std::move(a)), std::move(b));
                default:  return nullptr;
            }
        }

    } // namespace

    std::unique_ptr< Expr > ReadAsBitwiseOfSubterms(
        const Expr &expr, uint32_t num_vars, uint32_t bitwidth, const Options &opts
    ) {
        const uint64_t mask = Bitmask(bitwidth);
        const auto subterms = CollectSubterms(expr);

        // Compile root and subterms once for fast probe evaluation.
        const auto compiled_root = CompileExpr(expr, bitwidth);
        std::vector< CompiledExpr > compiled_subterms;
        compiled_subterms.reserve(subterms.size());
        size_t max_stack = compiled_root.stack_size;
        for (const Expr *sub : subterms) {
            compiled_subterms.push_back(CompileExpr(*sub, bitwidth));
            max_stack = std::max(max_stack, compiled_subterms.back().stack_size);
        }
        std::vector< uint64_t > stack(max_stack);

        // The same inputs for the root and every subterm: boundary values first, then words.
        std::mt19937_64 random(0xC0B5A11ULL ^ std::hash< Expr >{}(expr));
        static const uint64_t kBoundary[] = { 0, 1, 2, ~uint64_t{ 0 }, ~uint64_t{ 0 } - 1, uint64_t{ 1 } << 63,
                                              (uint64_t{ 1 } << 63) - 1 };
        std::vector< uint64_t > roots(kProbes);
        std::vector< std::vector< uint64_t > > values(subterms.size(), std::vector< uint64_t >(kProbes));
        std::vector< uint64_t > inputs(num_vars);
        for (size_t probe = 0; probe < kProbes; ++probe) {
            for (auto &input : inputs) {
                input = (probe < 24 ? kBoundary[random() % 7] : random()) & mask;
            }
            roots[probe] = EvalCompiledExpr(compiled_root, inputs, stack);
            for (size_t index = 0; index < subterms.size(); ++index) {
                values[index][probe] = EvalCompiledExpr(compiled_subterms[index], inputs, stack);
            }
        }

        if (std::all_of(roots.begin(), roots.end(), [&](uint64_t root) { return root == roots.front(); })) {
            return Expr::Constant(roots.front());
        }

        // The cheapest of the answers found: a large subterm that fits is no answer when a small
        // one does too.
        std::unique_ptr< Expr > best;
        const auto consider = [&](std::unique_ptr< Expr > answer) {
            if (!best || IsBetter(ComputeCost(*answer).cost, ComputeCost(*best).cost)) {
                best = std::move(answer);
            }
        };

        // One subterm: every bit a constant, the subterm's bit or its complement.
        for (size_t index = 0; index < subterms.size(); ++index) {
            const auto table = BitTableUnary(roots, values[index], mask);
            if (!table) {
                continue;
            }
            auto answer = CloneExpr(*subterms[index]);
            if (table->kept != mask) {
                answer = Expr::BitwiseAnd(std::move(answer), Expr::Constant(table->kept));
            }
            if (table->flipped != 0) {
                answer = Expr::BitwiseXor(std::move(answer), Expr::Constant(table->flipped));
            }
            consider(std::move(answer));
        }
        if (best) {
            return best;
        }

        // Two subterms: the sixteen functions of two bits, written as the bits each
        // combination sets and simplified as a function of two variables.
        const size_t paired = std::min(subterms.size(), kMaxPairedSubterms);
        for (size_t first = 0; first < paired; ++first) {
            for (size_t second = first + 1; second < paired; ++second) {
                const auto table_opt = BitTableBinary(roots, values[first], values[second], mask);
                if (!table_opt) {
                    continue;
                }
                if (table_opt->uniform_tt) {
                    if (auto direct = BuildUniformBinary(*table_opt->uniform_tt, *subterms[first], *subterms[second])) {
                        consider(std::move(direct));
                        continue;
                    }
                }
                const auto &sets = table_opt->sets;
                // Over two fresh variables: 0 is the first subterm, 1 the second.
                std::unique_ptr< Expr > function;
                for (unsigned combination = 0; combination < 4; ++combination) {
                    if (sets[combination] == 0) {
                        continue;
                    }
                    auto a = Expr::Variable(0);
                    auto b = Expr::Variable(1);
                    auto term = Expr::BitwiseAnd(
                        Expr::BitwiseAnd(
                            (combination & 1) != 0 ? std::move(a) : Expr::BitwiseNot(std::move(a)),
                            (combination & 2) != 0 ? std::move(b) : Expr::BitwiseNot(std::move(b))
                        ),
                        Expr::Constant(sets[combination])
                    );
                    function = function ? Expr::BitwiseOr(std::move(function), std::move(term)) : std::move(term);
                }
                if (!function) {
                    consider(Expr::Constant(0));
                    continue;
                }
                Options inner          = opts;
                inner.bitwidth         = bitwidth;
                inner.evaluator        = Evaluator{};
                inner.demanded_mask    = UINT64_MAX;
                inner.enabled_families = TechniqueFamily::kSemilinear | TechniqueFamily::kBitwise;
                const std::vector< std::string > names = { "a", "b" };
                auto result = Simplify(EvaluateBooleanSignature(*function, 2, bitwidth), names, function.get(), inner);
                auto simplified = CloneExpr(*function);
                if (result.has_value() && result->kind == SimplifyOutcome::Kind::kSimplified
                    && result->expr != nullptr)
                {
                    simplified = CloneExpr(*result->expr);
                    if (!result->real_vars.empty()) {
                        const auto support = TryBuildVarSupport(names, result->real_vars);
                        if (!support) {
                            continue;
                        }
                        RemapVarIndices(*simplified, *support);
                    }
                }
                // The fresh variables put back as the subterms they stand for.
                const auto substitute = [&](auto &&self, std::unique_ptr< Expr > node) -> std::unique_ptr< Expr > {
                    if (node->kind == Expr::Kind::kVariable) {
                        return CloneExpr(*subterms[node->var_index == 0 ? first : second]);
                    }
                    for (auto &child : node->children) {
                        child = self(self, std::move(child));
                    }
                    return node;
                };
                consider(substitute(substitute, std::move(simplified)));
            }
        }
        return best;
    }

} // namespace cobra
