#include "cobra/verify/ConstantProduct.h"
#include <bitwuzla/cpp/bitwuzla.h>
#include <gtest/gtest.h>
#include <cstdint>
#include <vector>

using namespace cobra;

namespace {

    uint64_t Mask(uint32_t width) { return width == 64 ? ~uint64_t{ 0 } : ((uint64_t{ 1 } << width) - 1); }

    std::vector< uint64_t > Constants(uint32_t width) {
        const uint64_t mask = Mask(width);
        std::vector< uint64_t > constants = {
            1, 2, 3, 5, 6, 0x1B3, 1099511628211ULL, 0x3FFFFFFFFFFFFFFEULL, 0x8000000000000000ULL,
            0xFFFFFFFFFFFFFFFFULL, 0xFFFFFEFFFFFFFE4DULL, 0xAAAAAAAAAAAAAAAAULL,
        };
        constants.push_back(uint64_t{ 1 } << (width - 1));
        constants.push_back((uint64_t{ 1 } << (width - 1)) | 1);
        std::vector< uint64_t > masked;
        for (const uint64_t c : constants) {
            if ((c & mask) != 0) {
                masked.push_back(c & mask);
                masked.push_back((uint64_t{ 0 } - c) & mask);
            }
        }
        return masked;
    }

} // namespace

// `c = ±odd · 2^shift`, with `odd` odd and its top bit, at the bits a product
// shifted by `shift` keeps, clear.
TEST(ConstantProductTest, FactorReadsTheConstant) {
    for (const uint32_t width : { 1u, 2u, 3u, 8u, 16u, 31u, 32u, 63u, 64u }) {
        const uint64_t mask = Mask(width);
        for (const uint64_t c : Constants(width)) {
            const auto factor = FactorOf(c, width);
            ASSERT_TRUE(factor.has_value()) << c << " at " << width;
            EXPECT_EQ(factor->odd & 1, 1u);
            const uint32_t bits = width - factor->shift;
            if (bits >= 2) {
                EXPECT_EQ(factor->odd >> (bits - 1), 0u) << c << " at " << width;
            }
            uint64_t value = factor->odd << factor->shift;
            if (factor->negated) {
                value = uint64_t{ 0 } - value;
            }
            EXPECT_EQ(value & mask, c) << c << " at " << width;
        }
        EXPECT_FALSE(FactorOf(0, width).has_value());
    }
}

TEST(ConstantProductTest, RelatedFactorsAreOneOddFactor) {
    const uint64_t k = 1099511628211ULL;
    EXPECT_TRUE(RelatedFactors(k, uint64_t{ 0 } - k, 64));
    EXPECT_TRUE(RelatedFactors(k, k << 3, 64));
    EXPECT_TRUE(RelatedFactors(uint64_t{ 0 } - k, k << 7, 64));
    EXPECT_FALSE(RelatedFactors(k, k, 64));
    EXPECT_FALSE(RelatedFactors(k, k + 2, 64));
    EXPECT_FALSE(RelatedFactors(0, k, 64));
    EXPECT_FALSE(RelatedFactors(3, 5, 8));
}

// The shared form is the product it stands for, for every operand: asked of the
// solver as `x * c != SharedConstantProduct(x, c)`, unsatisfiable.
TEST(ConstantProductTest, SharedProductIsTheProduct) {
    for (const uint32_t width : { 1u, 3u, 8u, 32u, 64u }) {
        for (const uint64_t c : Constants(width)) {
            bitwuzla::TermManager tm;
            const auto sort = tm.mk_bv_sort(width);
            const auto x    = tm.mk_const(sort, "x");
            const auto product = tm.mk_term(bitwuzla::Kind::BV_MUL, { x, tm.mk_bv_value_uint64(sort, c) });
            bitwuzla::Options options;
            options.set(bitwuzla::Option::TIME_LIMIT_PER, 10000);
            bitwuzla::Bitwuzla solver(tm, options);
            solver.assert_formula(
                tm.mk_term(bitwuzla::Kind::DISTINCT, { product, SharedConstantProduct(tm, x, c, width) })
            );
            EXPECT_EQ(solver.check_sat(), bitwuzla::Result::UNSAT) << c << " at " << width;
        }
    }
}

// Built on one product, `x * k` and `x * -k` are one circuit: their sum is zero
// at once, where two circuits of their own leave the solver to prove it.
TEST(ConstantProductTest, OppositeProductsShareOneCircuit) {
    const uint64_t k = 0xFFFFFEFFFFFFFE4DULL;
    bitwuzla::TermManager tm;
    const auto sort = tm.mk_bv_sort(64);
    const auto x    = tm.mk_const(sort, "x");
    ConstantProducts products;
    products.Note(x, k, 64);
    products.Note(x, uint64_t{ 0 } - k, 64);
    ASSERT_TRUE(products.Related());
    EXPECT_FALSE(products.Shared(x, k, 64));
    products.Share();
    ASSERT_TRUE(products.Shared(x, k, 64));
    ASSERT_TRUE(products.Shared(x, uint64_t{ 0 } - k, 64));
    const auto a = SharedConstantProduct(tm, x, k, 64);
    const auto b = SharedConstantProduct(tm, x, uint64_t{ 0 } - k, 64);
    EXPECT_EQ(a, tm.mk_term(bitwuzla::Kind::BV_NEG, { b }));
}

// Each encoding is the product it stands for: kPlain leaves it to the solver's
// multiplier (no term), kDense writes the non-adjacent form only where it is
// shorter, and kRelated writes the shared form exactly when the question also
// multiplies the operand by a related constant.
TEST(ConstantProductTest, EncodingsAreTheProduct) {
    for (const uint32_t width : { 8u, 64u }) {
        for (const uint64_t c : Constants(width)) {
            for (const auto encoding : { ConstantProductEncoding::kPlain, ConstantProductEncoding::kDense,
                                         ConstantProductEncoding::kRelated })
            {
                for (const bool related : { false, true }) {
                    bitwuzla::TermManager tm;
                    const auto sort    = tm.mk_bv_sort(width);
                    const auto x       = tm.mk_const(sort, "x");
                    const auto product = tm.mk_term(bitwuzla::Kind::BV_MUL, { x, tm.mk_bv_value_uint64(sort, c) });
                    const auto encoded = EncodeConstantProduct(tm, x, c, width, encoding, related);
                    if (encoding == ConstantProductEncoding::kPlain) {
                        EXPECT_FALSE(encoded.has_value());
                        continue;
                    }
                    if (encoding == ConstantProductEncoding::kDense || !related) {
                        EXPECT_EQ(encoded.has_value(), ConstantProduct(tm, x, c, width).has_value()) << c;
                    } else {
                        ASSERT_TRUE(encoded.has_value());
                        EXPECT_EQ(*encoded, SharedConstantProduct(tm, x, c, width));
                    }
                    if (!encoded) {
                        continue;
                    }
                    bitwuzla::Options options;
                    options.set(bitwuzla::Option::TIME_LIMIT_PER, 10000);
                    bitwuzla::Bitwuzla solver(tm, options);
                    solver.assert_formula(tm.mk_term(bitwuzla::Kind::DISTINCT, { product, *encoded }));
                    EXPECT_EQ(solver.check_sat(), bitwuzla::Result::UNSAT) << c << " at " << width;
                }
            }
        }
    }
}
