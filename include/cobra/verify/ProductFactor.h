#pragma once

// A constant as a product by it reads, and when two products of one value are
// products by the same odd factor. Shared by the solver encodings
// (cobra/verify/ConstantProduct.h) and the LLVM pass's reading of such products
// (`ConstantProductReading::kSharedLeaf`).

#include <bit>
#include <cstdint>
#include <optional>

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

    inline std::optional< ProductFactor > FactorOf(uint64_t c, uint32_t width) {
        if (width == 0 || width > 64) {
            return std::nullopt;
        }
        c &= width == 64 ? ~uint64_t{ 0 } : ((uint64_t{ 1 } << width) - 1);
        if (c == 0) {
            return std::nullopt;
        }
        const auto shift   = static_cast< uint32_t >(std::countr_zero(c));
        const uint32_t bits = width - shift;
        const uint64_t odd  = c >> shift;
        if (bits < 2 || (odd & (uint64_t{ 1 } << (bits - 1))) == 0) {
            return ProductFactor{ odd, shift, false };
        }
        const uint64_t kept = bits == 64 ? ~uint64_t{ 0 } : ((uint64_t{ 1 } << bits) - 1);
        return ProductFactor{ (uint64_t{ 0 } - odd) & kept, shift, true };
    }

    // Whether a product of one value by `a` and one by `b` are worth building on
    // one shared product: different constants with the same odd factor.
    inline bool RelatedFactors(uint64_t a, uint64_t b, uint32_t width) {
        const auto fa = FactorOf(a, width);
        const auto fb = FactorOf(b, width);
        return fa && fb && fa->odd == fb->odd && (fa->shift != fb->shift || fa->negated != fb->negated);
    }

} // namespace cobra
