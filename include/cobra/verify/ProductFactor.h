#pragma once

// A constant as a product by it reads, and when two products of one value are
// products by the same odd factor. Shared by the solver encodings
// (cobra/verify/ConstantProduct.h) and the LLVM pass's reading of such products
// (`ConstantProductReading::kSharedLeaf`).

#include <bit>
#include <cstdint>
#include <optional>
#include <utility>
#include <vector>

namespace cobra {

    // A constant as a product by it reads: `c = ±odd · 2^shift` modulo `2^width`.
    // A product by `c` and one by `-c` or by `c · 2^k` are products by the same
    // odd factor, and `odd` is the one of the pair `o`, `-o` (taken at the
    // `width - shift` bits a product shifted by `shift` keeps) whose top bit is
    // clear - so every constant of such a family names the same `odd`.
    struct ProductFactor
    {
        uint64_t odd;
        uint32_t shift;
        bool negated;
    };

    inline uint64_t ProductMask(uint32_t width) {
        return width >= 64 ? ~uint64_t{ 0 } : ((uint64_t{ 1 } << width) - 1);
    }

    // Multiplicative inverse of an odd `a` modulo `2^width` via Newton-Raphson.
    inline uint64_t OddModInverse(uint64_t a, uint32_t width) {
        const uint64_t mask = ProductMask(width);
        uint64_t inv        = 1;
        for (int i = 0; i < 6; ++i) {
            inv = (inv * (2ULL - a * inv)) & mask;
        }
        return inv & mask;
    }

    // Signed non-adjacent form (NAF) digits of `c mod 2^width` (low bit first).
    inline std::vector< std::pair< uint32_t, int > > NafDigits(uint64_t c, uint32_t width) {
        std::vector< std::pair< uint32_t, int > > digits;
        if (width == 0 || width > 64) {
            return digits;
        }
        c &= ProductMask(width);
        unsigned __int128 k = c;
        for (uint32_t position = 0; k != 0 && position < width; ++position, k >>= 1) {
            if ((k & 1) == 0) {
                continue;
            }
            const int digit = (k & 3) == 1 ? 1 : -1;
            digits.emplace_back(position, digit);
            if (digit == 1) {
                k -= 1;
            } else {
                k += 1;
            }
        }
        return digits;
    }

    inline size_t NafWeight(uint64_t c, uint32_t width) {
        if (width == 0 || width > 64) {
            return 64;
        }
        c &= ProductMask(width);
        size_t count        = 0;
        unsigned __int128 k = c;
        for (uint32_t position = 0; k != 0 && position < width; ++position, k >>= 1) {
            if ((k & 1) == 0) {
                continue;
            }
            ++count;
            if ((k & 3) == 1) {
                k -= 1;
            } else {
                k += 1;
            }
        }
        return count;
    }

    // How `x * target` can be built from a single shared odd product `y = x * odd_base`
    // without introducing a second multiplier:
    //   - `kModularRatio`: `target == ratio * odd_base (mod 2^width)` with sparse `ratio`
    //     (NAF weight <= 4), so `x * target == NAF(ratio, y)`.
    //   - `kAffineSparse`: `target == ±(odd_base << shift) + delta (mod 2^width)` with sparse
    //     `delta` (NAF weight <= 2), so `x * target == ±(y << shift) + NAF(delta, x)`.
    struct SharedProductRelation
    {
        enum class Kind : uint8_t { kNone, kModularRatio, kAffineSparse } kind = Kind::kNone;
        uint64_t ratio   = 0; // for kModularRatio
        uint32_t shift   = 0; // for kAffineSparse
        bool negated     = false; // for kAffineSparse
        uint64_t delta   = 0; // for kAffineSparse
        size_t cost      = 64;
    };

    inline SharedProductRelation
    FindSharedProductRelation(uint64_t odd_base, uint64_t target, uint32_t width) {
        SharedProductRelation best;
        if (width == 0 || width > 64 || (odd_base & 1) == 0) {
            return best;
        }
        const uint64_t mask = ProductMask(width);
        odd_base &= mask;
        target &= mask;
        if (target == 0) {
            return best;
        }
        // 1. Modular ratio: `r = target * odd_base^-1 (mod 2^width)`.
        const uint64_t ratio  = (target * OddModInverse(odd_base, width)) & mask;
        const size_t r_weight = NafWeight(ratio, width);
        if (r_weight <= 4) {
            best.kind  = SharedProductRelation::Kind::kModularRatio;
            best.ratio = ratio;
            best.cost  = r_weight;
            if (r_weight <= 1) {
                return best;
            }
        }
        // 2. Affine-sparse difference: `target == ±(odd_base << s) + delta`.
        const uint32_t max_shift = width > 1 ? std::min< uint32_t >(width - 1, 3) : 0;
        for (uint32_t s = 0; s <= max_shift; ++s) {
            const uint64_t shifted = (odd_base << s) & mask;
            for (const bool neg : { false, true }) {
                const uint64_t signed_base = neg ? ((uint64_t{ 0 } - shifted) & mask) : shifted;
                const uint64_t delta       = (target - signed_base) & mask;
                const size_t d_weight      = NafWeight(delta, width);
                if (d_weight <= 2 && (1 + d_weight) < best.cost) {
                    best.kind    = SharedProductRelation::Kind::kAffineSparse;
                    best.shift   = s;
                    best.negated = neg;
                    best.delta   = delta;
                    best.cost    = 1 + d_weight;
                }
            }
        }
        return best;
    }

    inline std::optional< ProductFactor > FactorOf(uint64_t c, uint32_t width) {
        if (width == 0 || width > 64) {
            return std::nullopt;
        }
        c &= ProductMask(width);
        if (c == 0) {
            return std::nullopt;
        }
        const auto shift    = static_cast< uint32_t >(std::countr_zero(c));
        const uint32_t bits = width - shift;
        const uint64_t odd  = c >> shift;
        if (bits < 2 || (odd & (uint64_t{ 1 } << (bits - 1))) == 0) {
            return ProductFactor{ odd, shift, false };
        }
        const uint64_t kept = ProductMask(bits);
        return ProductFactor{ (uint64_t{ 0 } - odd) & kept, shift, true };
    }

    // Whether a product of one value by `a` and one by `b` are products by the
    // same odd factor (different constants with `fa->odd == fb->odd`).
    inline bool RelatedFactors(uint64_t a, uint64_t b, uint32_t width) {
        const auto fa = FactorOf(a, width);
        const auto fb = FactorOf(b, width);
        return fa && fb && fa->odd == fb->odd && (fa->shift != fb->shift || fa->negated != fb->negated);
    }

    // Whether two constant products of one value can share a single multiplier via
    // same odd factor, sparse modular ratio (`NafWeight <= 4`), or affine-sparse
    // difference (`NafWeight <= 2`).
    inline bool RelatedBySharedProduct(uint64_t a, uint64_t b, uint32_t width) {
        if (width == 0 || width > 64) {
            return false;
        }
        const uint64_t mask = ProductMask(width);
        a &= mask;
        b &= mask;
        if (a == b || a == 0 || b == 0) {
            return false;
        }
        if (RelatedFactors(a, b, width)) {
            return true;
        }
        const auto fa = FactorOf(a, width);
        const auto fb = FactorOf(b, width);
        if (!fa || !fb) {
            return false;
        }
        return FindSharedProductRelation(fa->odd, b, width).kind != SharedProductRelation::Kind::kNone
            || FindSharedProductRelation(fb->odd, a, width).kind != SharedProductRelation::Kind::kNone;
    }

} // namespace cobra
