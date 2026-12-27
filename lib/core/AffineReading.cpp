#include "cobra/core/AffineReading.h"

#include "cobra/core/BitWidth.h"
#include "cobra/core/CompiledExpr.h"
#include "cobra/core/ExprCost.h"
#include "cobra/core/SignatureChecker.h"

#include <algorithm>
#include <array>
#include <bit>
#include <optional>
#include <random>

namespace cobra {

    namespace {

        // Probes on random inputs, past the ones that move a single leaf.
        constexpr size_t kRandomProbes = 64;
        // How many fits the search for the constant xored in may try.
        constexpr size_t kMaxFits = 1024;

        // What a leaf can be: the bits that vary with its variable, and the
        // value it reads when the variable is zero.
        struct LeafRange
        {
            uint64_t free   = 0;
            uint64_t base   = 0;
            uint32_t lowest = 0;
            uint32_t top    = 0;
            // Whether the top bit of the leaf is a basis term of its own: the
            // leaf is narrower than the tree, and has more than one free bit.
            bool sign = false;
        };

        // The fitted function on the low `bits` bits: `f ^ xor_constant` is
        // `constant + sum(linear[i] * (L_i - L_i(0))) + sum(sign[i] * (s_i - s_i(0)))`.
        struct Fit
        {
            uint64_t constant = 0;
            std::vector< uint64_t > linear;
            std::vector< uint64_t > sign;
        };

        struct Probes
        {
            std::vector< uint64_t > root;
            // Per probe, per leaf: the leaf's value and its top bit, less their
            // values on the probe where every variable is zero.
            std::vector< std::vector< uint64_t > > moved;
            std::vector< std::vector< uint64_t > > sign_moved;
        };

        // The coefficients the probes that move one leaf say `f ^ xor_constant`
        // has on its low `bits` bits, if they are coefficients at all; and
        // whether every probe agrees with them.
        std::optional< Fit > FitLowBits(
            const Probes &probes, const std::vector< LeafRange > &ranges, uint64_t xor_constant,
            uint32_t bits
        ) {
            const uint64_t mask = Bitmask(bits);
            const size_t leaves = ranges.size();
            const auto value    = [&](size_t probe) { return (probes.root[probe] ^ xor_constant) & mask; };
            Fit fit;
            fit.constant = value(0);
            fit.linear.assign(leaves, 0);
            fit.sign.assign(leaves, 0);
            // Probe `1 + i` moves leaf `i` by its lowest free bit, and probe
            // `1 + leaves + i` by its top one.
            for (size_t leaf = 0; leaf < leaves; ++leaf) {
                const auto &range = ranges[leaf];
                if (range.free == 0) {
                    continue;
                }
                const uint64_t moved = (value(1 + leaf) - fit.constant) & mask;
                if (range.lowest >= bits) {
                    if (moved != 0) {
                        return std::nullopt;
                    }
                    continue;
                }
                if ((moved & Bitmask(range.lowest)) != 0) {
                    return std::nullopt;
                }
                fit.linear[leaf] = moved >> range.lowest;
                if (range.sign) {
                    const uint64_t top = (value(1 + leaves + leaf) - fit.constant) & mask;
                    fit.sign[leaf]     = (top - fit.linear[leaf] * (uint64_t{ 1 } << range.top)) & mask;
                }
            }
            for (size_t probe = 0; probe < probes.root.size(); ++probe) {
                uint64_t predicted = fit.constant;
                for (size_t leaf = 0; leaf < leaves; ++leaf) {
                    predicted += fit.linear[leaf] * probes.moved[probe][leaf]
                        + fit.sign[leaf] * probes.sign_moved[probe][leaf];
                }
                if (((predicted ^ value(probe)) & mask) != 0) {
                    return std::nullopt;
                }
            }
            return fit;
        }

        // `value` modulo `2^bits`, as the integer nearest zero: a coefficient of
        // all ones is -1, which the rewrite spells as a subtraction.
        uint64_t Signed(uint64_t value, uint32_t bits, uint32_t bitwidth) {
            value &= Bitmask(bits);
            if (bits < 64 && bits > 0 && ((value >> (bits - 1)) & 1) != 0) {
                value |= ~Bitmask(bits);
            }
            return value & Bitmask(bitwidth);
        }

        std::unique_ptr< Expr > Term(uint64_t coefficient, std::unique_ptr< Expr > operand, uint32_t bitwidth) {
            coefficient &= Bitmask(bitwidth);
            if (coefficient == 1) {
                return operand;
            }
            if (coefficient == Bitmask(bitwidth)) {
                return Expr::Negate(std::move(operand));
            }
            return Expr::Mul(Expr::Constant(coefficient), std::move(operand));
        }

        // `fit` written over the leaves as the tree reads them:
        // `(constant + sum(a_i * L_i) + sum(c_i * s_i)) ^ xor_constant` on the low
        // `bits` bits - or its complement, `A ^ C` being `~A ^ ~C` and `~A` the
        // same sum with every coefficient negated, less one. Which of the two is
        // cheaper depends on the signs the coefficients came out with.
        std::unique_ptr< Expr > Build(
            const Fit &fit, const std::vector< LeafRange > &ranges,
            const std::vector< std::unique_ptr< Expr > > &leaves, uint64_t xor_constant, uint32_t bits,
            uint32_t bitwidth, bool complement
        ) {
            const uint64_t full = Bitmask(bitwidth);
            const uint64_t mask = Bitmask(bits);
            const size_t count  = ranges.size();
            // The fit is relative to every leaf at its base; the sum is absolute.
            uint64_t constant = fit.constant;
            for (size_t leaf = 0; leaf < count; ++leaf) {
                const auto &range = ranges[leaf];
                if (range.free != 0 && range.lowest < bits) {
                    constant -= (fit.linear[leaf] & Bitmask(bits - range.lowest)) * range.base
                        + fit.sign[leaf] * ((range.base >> range.top) & 1);
                }
            }
            std::unique_ptr< Expr > sum;
            const auto add = [&](std::unique_ptr< Expr > term) {
                sum = sum == nullptr ? std::move(term) : Expr::Add(std::move(sum), std::move(term));
            };
            for (size_t leaf = 0; leaf < count; ++leaf) {
                const auto &range = ranges[leaf];
                if (range.free == 0 || range.lowest >= bits) {
                    continue;
                }
                const uint32_t span   = bits - range.lowest;
                const uint64_t linear = fit.linear[leaf] & Bitmask(span);
                const uint64_t a      = Signed(complement ? 0 - linear : linear, span, bitwidth);
                const uint64_t c      = (complement ? 0 - fit.sign[leaf] : fit.sign[leaf]) & mask;
                if ((a & Bitmask(span)) == 0 && c == 0) {
                    continue;
                }
                // `a * L - a * 2^(t+1) * s` is `a` times the sign extension of `L`
                // from its top free bit, `(L ^ 2^t) - 2^t`.
                const uint64_t sign_bit = uint64_t{ 1 } << range.top;
                if (range.sign && c != 0 && ((c + a * (sign_bit << 1)) & mask) == 0) {
                    auto extended = Expr::Add(
                        Expr::BitwiseXor(CloneExpr(*leaves[leaf]), Expr::Constant(sign_bit)),
                        Expr::Constant((~sign_bit + 1) & full)
                    );
                    add(Term(a, std::move(extended), bitwidth));
                    continue;
                }
                // `a * L + c * s == a * (L & ~2^t) + (c + a * 2^t) * s` where `s = (L >> t) & 1`.
                // When `c' = (c + a * 2^t) & mask` collapses a large non-power-of-2 constant `c`
                // to zero or a power-of-2 shift (e.g. wide-shift sign-bit adjustment), split `L`
                // into its low bits and top bit so the rewrite is branchless and compact.
                if (range.sign && c != 0 && (a & Bitmask(span)) != 0) {
                    const uint64_t c_split    = (c + a * sign_bit) & mask;
                    const bool c_simple       = (c == 1 || c == mask || std::has_single_bit(c));
                    const bool split_simple   = (c_split == 0 || std::has_single_bit(c_split));
                    if (split_simple && !c_simple) {
                        const uint64_t low_mask = (range.base | range.free) & ~sign_bit;
                        auto low_leaf =
                            Expr::BitwiseAnd(CloneExpr(*leaves[leaf]), Expr::Constant(low_mask));
                        add(Term(a, std::move(low_leaf), bitwidth));
                        if (c_split != 0) {
                            auto top = Expr::LogicalShr(CloneExpr(*leaves[leaf]), range.top);
                            if (((range.base | range.free) >> (range.top + 1)) != 0) {
                                top = Expr::BitwiseAnd(std::move(top), Expr::Constant(1));
                            }
                            add(Term(Signed(c_split, bits, bitwidth), std::move(top), bitwidth));
                        }
                        continue;
                    }
                }
                if ((a & Bitmask(span)) != 0) {
                    // On bits the leaf's masks leave alone the masks say nothing:
                    // a narrow leaf under a reader of its own width is the variable.
                    const bool unmasked = (range.free & mask) == mask && (range.base & mask) == 0;
                    add(Term(
                        a, unmasked ? Expr::Variable(static_cast< uint32_t >(leaf)) : CloneExpr(*leaves[leaf]),
                        bitwidth
                    ));
                }
                if (c != 0) {
                    auto top = Expr::LogicalShr(CloneExpr(*leaves[leaf]), range.top);
                    if (((range.base | range.free) >> (range.top + 1)) != 0) {
                        top = Expr::BitwiseAnd(std::move(top), Expr::Constant(1));
                    }
                    add(Term(Signed(c, bits, bitwidth), std::move(top), bitwidth));
                }
            }
            const uint64_t k = Signed(complement ? ~constant : constant, bits, bitwidth);
            const uint64_t x = (complement ? ~xor_constant : xor_constant) & mask;
            if (sum == nullptr) {
                return Expr::Constant((k ^ x) & mask);
            }
            if ((k & mask) != 0) {
                sum = Expr::Add(std::move(sum), Expr::Constant(k));
            }
            if (x != 0) {
                sum = Expr::BitwiseXor(std::move(sum), Expr::Constant(x));
            }
            return sum;
        }

        // Collect the union of explicit constant AND masks applied directly to each
        // variable across `expr`. When every use of variable `i` is masked by some
        // submask of `M_i` (`x & M_i`), the root only depends on `x & M_i` and fitting
        // an affine form over the masked leaf `leaves[i] & M_i` recovers carry-sub and
        // shifted-carry-XOR identities that fail when bits outside `M_i` are moved.
        std::vector< uint64_t > CollectExplicitLeafMasks(const Expr &expr, size_t count, uint64_t full) {
            std::vector< uint64_t > masks(count, 0);
            std::vector< bool > unmasked(count, false);
            std::vector< const Expr * > work{ &expr };
            while (!work.empty()) {
                const Expr *node = work.back();
                work.pop_back();
                if (node->kind == Expr::Kind::kVariable) {
                    if (node->var_index < count) {
                        unmasked[node->var_index] = true;
                    }
                    continue;
                }
                if (node->kind == Expr::Kind::kAnd && node->children.size() == 2) {
                    for (unsigned side = 0; side < 2; ++side) {
                        const auto &v = *node->children[side];
                        const auto &c = *node->children[1 - side];
                        if (v.kind == Expr::Kind::kVariable && c.kind == Expr::Kind::kConstant) {
                            if (v.var_index < count) {
                                masks[v.var_index] |= c.constant_val & full;
                            }
                            goto next_node;
                        }
                    }
                }
                for (const auto &child : node->children) {
                    work.push_back(child.get());
                }
            next_node:;
            }
            for (size_t i = 0; i < count; ++i) {
                if (unmasked[i] || masks[i] == 0) {
                    masks[i] = full;
                }
            }
            return masks;
        }

        // Empirical 1-bit sensitivity discovery: for each leaf `i`, probe flipping every
        // free bit `b` across deterministic base inputs. Any bit whose flip never changes
        // the root under `demanded` is insensitive; fitting an affine/xor form over
        // `leaves[i] & sensitive_i` recovers masked-input MBA identities (carry-sub,
        // shifted-carry-xor, masked-sub-xor) even when the raw leaf appears unmasked in
        // carry subtrees. Every proposed rewrite is verified by full SMT proof before use.
        std::vector< uint64_t > ComputeSensitiveLeafMasks(
            const Expr &expr, const std::vector< std::unique_ptr< Expr > > &leaves,
            uint32_t bitwidth, uint64_t demanded
        ) {
            const uint64_t full = Bitmask(bitwidth);
            const size_t count  = leaves.size();
            std::vector< uint64_t > masks(count, full);
            if (count == 0 || count > 4 || bitwidth == 0 || bitwidth > 64) {
                return masks;
            }
            const uint64_t dmask = demanded & full;
            const auto compiled  = CompileExpr(expr, bitwidth);
            std::vector< uint64_t > stack(compiled.stack_size);
            std::mt19937_64 rng(0x5E451717ULL ^ std::hash< Expr >{}(expr));
            constexpr size_t kBaseProbes = 6;
            std::array< std::vector< uint64_t >, kBaseProbes > bases;
            std::array< uint64_t, kBaseProbes > base_vals{};
            for (size_t p = 0; p < kBaseProbes; ++p) {
                bases[p].resize(count);
                for (size_t i = 0; i < count; ++i) {
                    bases[p][i] = (p == 0 ? 0ULL : (p == 1 ? full : (rng() & full)));
                }
                base_vals[p] = EvalCompiledExpr(compiled, bases[p], stack) & dmask;
            }
            const std::vector< uint64_t > zeros(count, 0);
            for (size_t i = 0; i < count; ++i) {
                if (leaves[i] == nullptr) {
                    continue;
                }
                std::vector< uint64_t > ones(count, 0);
                ones[i] = full;
                const uint64_t free =
                    (EvalExpr(*leaves[i], zeros, bitwidth) ^ EvalExpr(*leaves[i], ones, bitwidth))
                    & full;
                uint64_t sensitive = 0;
                uint64_t rem       = free;
                while (rem != 0) {
                    const uint32_t b   = static_cast< uint32_t >(std::countr_zero(rem));
                    rem               &= rem - 1;
                    const uint64_t bit = uint64_t{ 1 } << b;
                    bool affects       = false;
                    for (size_t p = 0; p < kBaseProbes; ++p) {
                        auto input  = bases[p];
                        input[i]   ^= bit;
                        if ((EvalCompiledExpr(compiled, input, stack) & dmask) != base_vals[p]) {
                            affects = true;
                            break;
                        }
                    }
                    if (affects) {
                        sensitive |= bit;
                    }
                }
                if (std::popcount(sensitive) >= 2 && sensitive != free) {
                    masks[i] = sensitive;
                }
            }
            return masks;
        }

        std::unique_ptr< Expr > ReadAsAffineOfLeavesImpl(
            const Expr &expr, const std::vector< std::unique_ptr< Expr > > &leaves, uint32_t bitwidth,
            uint64_t demanded
        ) {
        const uint64_t full = Bitmask(bitwidth);
        demanded &= full;
        if (demanded == 0 || bitwidth == 0 || bitwidth > 64) {
            return nullptr;
        }
        const uint32_t bits  = 64 - static_cast< uint32_t >(std::countl_zero(demanded));
        const size_t count   = leaves.size();
        const std::vector< uint64_t > zeros(count, 0);

        std::vector< LeafRange > ranges(count);
        for (size_t leaf = 0; leaf < count; ++leaf) {
            if (leaves[leaf] == nullptr) {
                return nullptr;
            }
            std::vector< uint64_t > ones(count, 0);
            ones[leaf]    = full;
            auto &range   = ranges[leaf];
            range.base    = EvalExpr(*leaves[leaf], zeros, bitwidth);
            range.free    = (range.base ^ EvalExpr(*leaves[leaf], ones, bitwidth)) & full;
            if (range.free == 0) {
                continue;
            }
            range.lowest = static_cast< uint32_t >(std::countr_zero(range.free));
            range.top    = 63 - static_cast< uint32_t >(std::countl_zero(range.free));
            range.sign   = range.top + 1 < bitwidth && range.top > range.lowest;
        }

        // The probe with every variable zero, then one per leaf moved by its
        // lowest free bit, one per leaf moved by its top bit, and the rest.
        std::vector< std::vector< uint64_t > > inputs;
        inputs.push_back(zeros);
        for (size_t leaf = 0; leaf < count; ++leaf) {
            auto input  = zeros;
            input[leaf] = ranges[leaf].free == 0 ? 0 : uint64_t{ 1 } << ranges[leaf].lowest;
            inputs.push_back(std::move(input));
        }
        for (size_t leaf = 0; leaf < count; ++leaf) {
            auto input  = zeros;
            input[leaf] = ranges[leaf].free == 0 ? 0 : uint64_t{ 1 } << ranges[leaf].top;
            inputs.push_back(std::move(input));
        }
        std::mt19937_64 random(0xAFF1E5EEDULL ^ std::hash< Expr >{}(expr));
        for (size_t leaf = 0; leaf < count; ++leaf) {
            auto input  = zeros;
            input[leaf] = full;
            inputs.push_back(std::move(input));
        }
        for (size_t probe = 0; probe < kRandomProbes; ++probe) {
            std::vector< uint64_t > input(count);
            for (auto &value : input) {
                // Some leaves at an edge of their range, the rest anywhere.
                switch (random() % 6) {
                    case 0:
                        value = 0;
                        break;
                    case 1:
                        value = full;
                        break;
                    default:
                        value = random() & full;
                        break;
                }
            }
            inputs.push_back(std::move(input));
        }

        Probes probes;
        probes.root.reserve(inputs.size());
        for (const auto &input : inputs) {
            probes.root.push_back(EvalExpr(expr, input, bitwidth));
            std::vector< uint64_t > moved(count, 0);
            std::vector< uint64_t > sign_moved(count, 0);
            for (size_t leaf = 0; leaf < count; ++leaf) {
                const auto &range = ranges[leaf];
                if (range.free == 0) {
                    continue;
                }
                const uint64_t value = EvalExpr(*leaves[leaf], input, bitwidth);
                moved[leaf]          = value - range.base;
                if (range.sign) {
                    sign_moved[leaf] = ((value >> range.top) & 1) - ((range.base >> range.top) & 1);
                }
            }
            probes.moved.push_back(std::move(moved));
            probes.sign_moved.push_back(std::move(sign_moved));
        }

        // The constant xored in. Where the sum has no constant of its own, it
        // is the root's value on the probe where every leaf is at its base,
        // which one fit tells. Otherwise it is read one bit at a time from the
        // bottom: both values of a bit can fit the bits up to it - the
        // coefficients' top bits take up the difference - and only one of them
        // go on fitting the bits above, so a bit that leads nowhere is taken
        // back.
        const uint64_t mask = Bitmask(bits);
        std::vector< uint64_t > xors;
        if (FitLowBits(probes, ranges, probes.root[0] & mask, bits)) {
            xors.push_back(probes.root[0] & mask);
        }
        size_t budget     = kMaxFits;
        const auto search = [&](auto &&self, uint32_t bit, uint64_t so_far) -> bool {
            if (bit == bits) {
                if (std::find(xors.begin(), xors.end(), so_far) == xors.end()) {
                    xors.push_back(so_far);
                }
                return true;
            }
            for (uint64_t choice = 0; choice < 2; ++choice) {
                if (budget == 0) {
                    return false;
                }
                --budget;
                const uint64_t next = so_far | (choice << bit);
                if (FitLowBits(probes, ranges, next, bit + 1) && self(self, bit + 1, next)) {
                    return true;
                }
            }
            return false;
        };
        search(search, 0, 0);

        std::unique_ptr< Expr > best;
        for (const uint64_t xor_constant : xors) {
            const auto fit = FitLowBits(probes, ranges, xor_constant, bits);
            if (!fit) {
                continue;
            }
            for (const bool complement : { false, true }) {
                auto answer = Build(*fit, ranges, leaves, xor_constant, bits, bitwidth, complement);
                if (!best || IsBetter(ComputeCost(*answer).cost, ComputeCost(*best).cost)) {
                    best = std::move(answer);
                }
            }
        }
        return best;
        }

        // Periodic low-bit affine recovery for 1-variable functions:
        // recovers `f(x) = a*x + b + T[x & (2^k - 1)]` (`k in {1, 2}`) when every residue
        // class `x == r (mod 2^k)` shares the exact same slope `a` across all probes
        // (e.g. coupled low-bit XOR/OR perturbations of affine constant products).
        std::unique_ptr< Expr > ReadAsPeriodicLowBitAffine(
            const Expr &expr, const Expr &leaf, uint32_t bitwidth, uint64_t demanded
        ) {
            const uint64_t full = Bitmask(bitwidth);
            demanded &= full;
            if (demanded == 0 || bitwidth < 4 || bitwidth > 64) {
                return nullptr;
            }
            const uint32_t bits = 64 - static_cast< uint32_t >(std::countl_zero(demanded));
            if (bits < 4) {
                return nullptr;
            }
            const uint64_t mask = Bitmask(bits);
            const uint64_t l0   = EvalExpr(leaf, { 0ULL }, bitwidth);
            const uint64_t l1   = EvalExpr(leaf, { full }, bitwidth);
            const uint64_t free = (l0 ^ l1) & full;
            if ((free & 1ULL) == 0) {
                return nullptr;
            }
            const bool unmasked = (free & mask) == mask && (l0 & mask) == 0;
            std::mt19937_64 rng(0x9E3779B97F4A7C15ULL ^ std::hash< Expr >{}(expr));

            for (uint32_t k = 1; k <= 2; ++k) {
                const uint64_t step = uint64_t{ 1 } << k;
                const uint64_t rmask = step - 1;
                if ((free & rmask) != rmask || (free & step) == 0 || k >= bits) {
                    continue;
                }
                const uint64_t f0    = EvalExpr(expr, { 0ULL }, bitwidth) & mask;
                const uint64_t fstep = EvalExpr(expr, { step }, bitwidth) & mask;
                const uint64_t lstep = EvalExpr(leaf, { step }, bitwidth) & mask;
                const uint64_t dl    = (lstep - (l0 & mask)) & mask;
                if (dl != step) {
                    continue;
                }
                const uint64_t df = (fstep - f0) & mask;
                if ((df & rmask) != 0) {
                    continue;
                }
                uint64_t slope = df >> k;
                const uint32_t low_span = bits - k;
                slope = Signed(slope, low_span, bitwidth);
                if ((slope & mask) == 0) {
                    continue;
                }

                // Build table indexed strictly by `lx & rmask` (matching emitted `leaf & rmask`).
                std::array< uint64_t, 4 > table{};
                std::array< bool, 4 > seen_r{};
                for (uint64_t x_r = 0; x_r < step; ++x_r) {
                    const uint64_t lr = EvalExpr(leaf, { x_r }, bitwidth) & mask;
                    const uint64_t fr = EvalExpr(expr, { x_r }, bitwidth) & mask;
                    const uint64_t r  = lr & rmask;
                    if (seen_r[r]) {
                        break;
                    }
                    seen_r[r] = true;
                    table[r]  = (fr - (slope * lr)) & mask;
                }
                bool all_residues = true;
                for (uint64_t r = 0; r < step; ++r) {
                    if (!seen_r[r]) {
                        all_residues = false;
                        break;
                    }
                }
                if (!all_residues) {
                    continue;
                }
                // Absorb top-bit slope discrepancy into `slope` so pure affine functions
                // whose top bits weren't determined by `df >> k` collapse to `slope * leaf + b0`
                // instead of emitting spurious `±2^(bits-1) * (leaf & 1)` terms.
                if (k == 1) {
                    const uint64_t msb = uint64_t{ 1 } << (bits - 1);
                    const uint64_t d1  = (table[1] - table[0]) & mask;
                    if (d1 == msb) {
                        slope    = (slope ^ msb) & mask;
                        table[1] = table[0];
                    }
                }
                // Validate on 48 random full-width probes indexed by `lx & rmask`.
                bool all_match = true;
                std::array< uint64_t, 48 > probe_xs{};
                for (size_t p = 0; p < 48; ++p) {
                    const uint64_t x    = (p < 4 ? ((full - p) & full) : (rng() & full));
                    probe_xs[p]         = x;
                    const uint64_t lx   = EvalExpr(leaf, { x }, bitwidth) & mask;
                    const uint64_t fx   = EvalExpr(expr, { x }, bitwidth) & mask;
                    const uint64_t r    = lx & rmask;
                    const uint64_t pred = ((slope * lx) + table[r]) & mask;
                    if (pred != fx) {
                        all_match = false;
                        break;
                    }
                }
                if (!all_match) {
                    continue;
                }
                // Build compact expression from `slope * leaf + table[leaf & rmask]`.
                auto mk_leaf = [&]() {
                    return unmasked ? Expr::Variable(0) : CloneExpr(leaf);
                };
                const uint64_t b0 = table[0];
                std::unique_ptr< Expr > res;
                const auto add_term = [&](std::unique_ptr< Expr > t) {
                    res = res == nullptr ? std::move(t) : Expr::Add(std::move(res), std::move(t));
                };
                if ((slope & mask) != 0) {
                    add_term(Term(slope, mk_leaf(), bitwidth));
                }
                if ((b0 & mask) != 0) {
                    add_term(Expr::Constant(Signed(b0, bits, bitwidth)));
                }
                if (k == 1) {
                    const uint64_t d1 = (table[1] - b0) & mask;
                    if (d1 != 0) {
                        add_term(Term(
                            Signed(d1, bits, bitwidth),
                            Expr::BitwiseAnd(mk_leaf(), Expr::Constant(1)),
                            bitwidth
                        ));
                    }
                } else {
                    // Möbius inversion on `r in {0,1,2,3}` with `b0 = (leaf & 1)`, `b1 = (leaf & 2) >> 1`.
                    const uint64_t c1  = (table[1] - table[0]) & mask;
                    const uint64_t c2  = (table[2] - table[0]) & mask;
                    const uint64_t c12 = (table[3] - table[1] - table[2] + table[0]) & mask;
                    if (c1 == (c2 >> 1) && (c2 & 1ULL) == 0 && c12 == 0) {
                        if (c1 != 0) {
                            add_term(Term(
                                Signed(c1, bits, bitwidth),
                                Expr::BitwiseAnd(mk_leaf(), Expr::Constant(3)),
                                bitwidth
                            ));
                        }
                    } else {
                        if (c1 != 0) {
                            add_term(Term(
                                Signed(c1, bits, bitwidth),
                                Expr::BitwiseAnd(mk_leaf(), Expr::Constant(1)),
                                bitwidth
                            ));
                        }
                        if (c2 != 0) {
                            if ((c2 & 1ULL) == 0) {
                                add_term(Term(
                                    Signed(c2 >> 1, bits - 1, bitwidth),
                                    Expr::BitwiseAnd(mk_leaf(), Expr::Constant(2)),
                                    bitwidth
                                ));
                            } else {
                                add_term(Term(
                                    Signed(c2, bits, bitwidth),
                                    Expr::BitwiseAnd(
                                        Expr::LogicalShr(mk_leaf(), 1), Expr::Constant(1)
                                    ),
                                    bitwidth
                                ));
                            }
                        }
                        if (c12 != 0) {
                            auto b0_e = Expr::BitwiseAnd(mk_leaf(), Expr::Constant(1));
                            auto b1_e = Expr::BitwiseAnd(
                                Expr::LogicalShr(mk_leaf(), 1), Expr::Constant(1)
                            );
                            add_term(Term(
                                Signed(c12, bits, bitwidth),
                                Expr::BitwiseAnd(std::move(b0_e), std::move(b1_e)),
                                bitwidth
                            ));
                        }
                    }
                }
                if (res == nullptr) {
                    res = Expr::Constant(0);
                }
                // Verify the reconstructed AST agrees with `expr` on every probe before returning.
                bool ast_ok = true;
                for (const uint64_t x : probe_xs) {
                    if ((EvalExpr(*res, { x }, bitwidth) & mask) != (EvalExpr(expr, { x }, bitwidth) & mask)) {
                        ast_ok = false;
                        break;
                    }
                }
                if (!ast_ok) {
                    continue;
                }
                return res;
            }
            return nullptr;
        }

    } // namespace

    std::unique_ptr< Expr > ReadAsAffineOfLeaves(
        const Expr &expr, const std::vector< std::unique_ptr< Expr > > &leaves, uint32_t bitwidth,
        uint64_t demanded
    ) {
        if (auto direct = ReadAsAffineOfLeavesImpl(expr, leaves, bitwidth, demanded)) {
            return direct;
        }
        if (bitwidth == 0 || bitwidth > 64 || leaves.empty()) {
            return nullptr;
        }
        const uint64_t full = Bitmask(bitwidth);
        const auto masks    = CollectExplicitLeafMasks(expr, leaves.size(), full);
        bool tightened      = false;
        std::vector< std::unique_ptr< Expr > > masked_leaves;
        masked_leaves.reserve(leaves.size());
        for (size_t i = 0; i < leaves.size(); ++i) {
            if (leaves[i] == nullptr) {
                return nullptr;
            }
            if (masks[i] != full) {
                tightened = true;
                masked_leaves.push_back(
                    Expr::BitwiseAnd(CloneExpr(*leaves[i]), Expr::Constant(masks[i]))
                );
            } else {
                masked_leaves.push_back(CloneExpr(*leaves[i]));
            }
        }
        if (tightened) {
            if (auto masked = ReadAsAffineOfLeavesImpl(expr, masked_leaves, bitwidth, demanded)) {
                return masked;
            }
        }
        const auto sens_masks = ComputeSensitiveLeafMasks(expr, leaves, bitwidth, demanded);
        bool sens_tightened   = false;
        std::vector< std::unique_ptr< Expr > > sens_leaves;
        sens_leaves.reserve(leaves.size());
        for (size_t i = 0; i < leaves.size(); ++i) {
            if (sens_masks[i] != full && sens_masks[i] != masks[i]) {
                sens_tightened = true;
                sens_leaves.push_back(
                    Expr::BitwiseAnd(CloneExpr(*leaves[i]), Expr::Constant(sens_masks[i]))
                );
            } else if (sens_masks[i] != full) {
                sens_leaves.push_back(
                    Expr::BitwiseAnd(CloneExpr(*leaves[i]), Expr::Constant(sens_masks[i]))
                );
            } else {
                sens_leaves.push_back(CloneExpr(*leaves[i]));
            }
        }
        if (sens_tightened) {
            if (auto sens = ReadAsAffineOfLeavesImpl(expr, sens_leaves, bitwidth, demanded)) {
                return sens;
            }
        }
        if (leaves.size() == 1 && leaves[0] != nullptr) {
            if (auto periodic = ReadAsPeriodicLowBitAffine(expr, *leaves[0], bitwidth, demanded)) {
                return periodic;
            }
        }
        // Output-fixed-bit masked affine fallback: when some bits of `expr` are
        // fixed to 0 or 1 across all probed inputs (e.g. `((x + 7) & 0x7FFFFFF0)`),
        // solve affine strictly over the varying bits and re-apply the output mask.
        {
            const uint64_t eff_demand = demanded & full;
            uint64_t or_all           = 0;
            uint64_t and_all          = eff_demand;
            uint64_t state            = 0xA5A5A5A59E3779B9ULL ^ (uint64_t{ bitwidth } << 8);
            const auto next           = [&] {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                return state;
            };
            std::vector< std::vector< uint64_t > > sample_inputs;
            std::vector< uint64_t > sample_outputs;
            sample_inputs.reserve(32);
            sample_outputs.reserve(32);
            static const uint64_t kEdges[] = {
                0, 1, 2, 3, 7, 8, ~uint64_t{ 0 }, ~uint64_t{ 0 } - 1
            };
            for (unsigned r = 0; r < 32; ++r) {
                std::vector< uint64_t > pt(leaves.size());
                for (size_t i = 0; i < leaves.size(); ++i) {
                    pt[i] = (r < 8 ? kEdges[r] : next()) & full;
                }
                const uint64_t out = EvalExpr(expr, pt, bitwidth) & eff_demand;
                or_all |= out;
                and_all &= out;
                sample_inputs.push_back(std::move(pt));
                sample_outputs.push_back(out);
            }
            const uint64_t varying = (or_all ^ and_all) & eff_demand;
            if (varying != 0 && varying != eff_demand) {
                auto try_masked_output =
                    [&](const std::vector< std::unique_ptr< Expr > > &cur_leaves)
                    -> std::unique_ptr< Expr > {
                    auto inner = ReadAsAffineOfLeavesImpl(expr, cur_leaves, bitwidth, varying);
                    if (inner == nullptr) {
                        return nullptr;
                    }
                    auto wrapped = Expr::BitwiseAnd(std::move(inner), Expr::Constant(varying));
                    if (and_all != 0) {
                        wrapped = Expr::BitwiseOr(std::move(wrapped), Expr::Constant(and_all));
                    }
                    for (size_t s = 0; s < sample_inputs.size(); ++s) {
                        if ((EvalExpr(*wrapped, sample_inputs[s], bitwidth) & eff_demand)
                            != sample_outputs[s])
                        {
                            return nullptr;
                        }
                    }
                    return wrapped;
                };
                if (auto res = try_masked_output(leaves)) {
                    return res;
                }
                if (tightened) {
                    if (auto res = try_masked_output(masked_leaves)) {
                        return res;
                    }
                }
                if (sens_tightened) {
                    if (auto res = try_masked_output(sens_leaves)) {
                        return res;
                    }
                }
                // Masked-add with trailing zeros (`((±leaf + b) & varying) | and_all`):
                // when `varying` has trailing zeros (`tz > 0`), `ReadAsAffineOfLeavesImpl`
                // cannot see the carry threshold `b mod 2^tz` by probing `x = 0` and `x = 1`.
                // Binary-search the single carry jump on `[0, 2^tz)` in O(tz) probes.
                if (leaves.size() == 1 && leaves[0] != nullptr) {
                    const uint32_t tz = static_cast< uint32_t >(std::countr_zero(varying));
                    if (tz > 0 && tz < bitwidth) {
                        const uint64_t l0   = EvalExpr(*leaves[0], { 0ULL }, bitwidth) & full;
                        const uint64_t l1   = EvalExpr(*leaves[0], { full }, bitwidth) & full;
                        const uint64_t free = (l0 ^ l1) & full;
                        const uint64_t step = uint64_t{ 1 } << tz;
                        const uint64_t low_mask = step - 1;
                        if ((free & (low_mask | step)) == (low_mask | step) && l0 == 0) {
                            const auto eval_var = [&](uint64_t x) {
                                return (EvalExpr(expr, { x }, bitwidth) & eff_demand) ^ and_all;
                            };
                            const uint64_t f0    = eval_var(0);
                            const uint64_t fstep = eval_var(step);
                            const uint64_t diff  = (fstep - f0) & varying;
                            const bool is_pos    = (diff == (step & varying));
                            const bool is_neg    = (diff == ((0ULL - step) & varying));
                            if (is_pos || is_neg) {
                                uint64_t lo = 1;
                                uint64_t hi = step;
                                while (lo < hi) {
                                    const uint64_t mid = lo + ((hi - lo) >> 1);
                                    if (eval_var(mid) == f0) {
                                        lo = mid + 1;
                                    } else {
                                        hi = mid;
                                    }
                                }
                                const uint64_t jump = lo;
                                const uint64_t b_low = is_pos
                                    ? ((step - jump) & low_mask)
                                    : ((jump - 1) & low_mask);
                                const uint64_t b = (f0 | b_low) & full;
                                const bool unmasked = (free & full) == full;
                                auto base = unmasked ? Expr::Variable(0) : CloneExpr(*leaves[0]);
                                if (is_neg) {
                                    base = Expr::Negate(std::move(base));
                                }
                                if (b != 0) {
                                    base = Expr::Add(std::move(base), Expr::Constant(b));
                                }
                                auto wrapped =
                                    Expr::BitwiseAnd(std::move(base), Expr::Constant(varying));
                                if (and_all != 0) {
                                    wrapped =
                                        Expr::BitwiseOr(std::move(wrapped), Expr::Constant(and_all));
                                }
                                bool ok = true;
                                for (size_t s = 0; s < sample_inputs.size(); ++s) {
                                    if ((EvalExpr(*wrapped, sample_inputs[s], bitwidth) & eff_demand)
                                        != sample_outputs[s])
                                    {
                                        ok = false;
                                        break;
                                    }
                                }
                                if (ok) {
                                    return wrapped;
                                }
                            }
                        }
                    }
                }
            }
        }
        return nullptr;
    }

} // namespace cobra
