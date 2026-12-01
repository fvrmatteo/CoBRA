#include "cobra/core/Expr.h"
#include "cobra/verify/Z3Verifier.h"
#include <gtest/gtest.h>
#include <memory>
#include <utility>

using namespace cobra;

// x + y: CoB coeffs [0, 1, 1, 0] should match Expr(x + y)
TEST(Z3VerifierTest, AffineXPlusYEquivalent) {
    std::vector< uint64_t > cob_coeffs = { 0, 1, 1, 0 };
    auto expr                          = Expr::Add(Expr::Variable(0), Expr::Variable(1));
    std::vector< std::string > vars    = { "x", "y" };

    auto result = Z3Verify(cob_coeffs, *expr, vars, 2, 64);
    EXPECT_TRUE(result.equivalent);
    EXPECT_TRUE(result.counterexample.empty());
}

// Constant: CoB coeffs [42] should match Expr(42)
TEST(Z3VerifierTest, ConstantEquivalent) {
    std::vector< uint64_t > cob_coeffs = { 42 };
    auto expr                          = Expr::Constant(42);
    std::vector< std::string > vars    = {};

    auto result = Z3Verify(cob_coeffs, *expr, vars, 0, 64);
    EXPECT_TRUE(result.equivalent);
}

// Mismatch: CoB coeffs [0, 1, 1, 0] vs Expr(x - y)
TEST(Z3VerifierTest, NonEquivalentDetected) {
    std::vector< uint64_t > cob_coeffs = { 0, 1, 1, 0 };
    // x - y = x + (-y)
    auto expr = Expr::Add(Expr::Variable(0), Expr::Negate(Expr::Variable(1)));
    std::vector< std::string > vars = { "x", "y" };

    auto result = Z3Verify(cob_coeffs, *expr, vars, 2, 64);
    EXPECT_FALSE(result.equivalent);
    EXPECT_FALSE(result.counterexample.empty());
}

// 8-bit: 3*x + 5*y with wrapping
TEST(Z3VerifierTest, Bitwidth8Equivalent) {
    // CoB coeffs for 3*x + 5*y: constant=0, x-coeff=3, y-coeff=5, x&y=0
    std::vector< uint64_t > cob_coeffs = { 0, 3, 5, 0 };
    auto expr                          = Expr::Add(
        Expr::Mul(Expr::Constant(3), Expr::Variable(0)),
        Expr::Mul(Expr::Constant(5), Expr::Variable(1))
    );
    std::vector< std::string > vars = { "x", "y" };

    auto result = Z3Verify(cob_coeffs, *expr, vars, 2, 8);
    EXPECT_TRUE(result.equivalent);
}

// Single variable: identity x
TEST(Z3VerifierTest, SingleVarIdentity) {
    std::vector< uint64_t > cob_coeffs = { 0, 1 };
    auto expr                          = Expr::Variable(0);
    std::vector< std::string > vars    = { "x" };

    auto result = Z3Verify(cob_coeffs, *expr, vars, 1, 64);
    EXPECT_TRUE(result.equivalent);
}

// Three variables: x + 2*y + 3*z
TEST(Z3VerifierTest, ThreeVarAffine) {
    // CoB indices: 0=const, 1=x, 2=y, 3=x&y, 4=z, 5=x&z, 6=y&z, 7=x&y&z
    std::vector< uint64_t > cob_coeffs = { 0, 1, 2, 0, 3, 0, 0, 0 };
    auto expr                          = Expr::Add(
        Expr::Add(Expr::Variable(0), Expr::Mul(Expr::Constant(2), Expr::Variable(1))),
        Expr::Mul(Expr::Constant(3), Expr::Variable(2))
    );
    std::vector< std::string > vars = { "x", "y", "z" };

    auto result = Z3Verify(cob_coeffs, *expr, vars, 3, 64);
    EXPECT_TRUE(result.equivalent);
}

// Non-affine: x & y (tests higher-order CoB term reconstruction)
TEST(Z3VerifierTest, NonAffineAndEquivalent) {
    // CoB of x & y: [0, 0, 0, 1]
    std::vector< uint64_t > cob_coeffs = { 0, 0, 0, 1 };
    auto expr                          = Expr::BitwiseAnd(Expr::Variable(0), Expr::Variable(1));
    std::vector< std::string > vars    = { "x", "y" };

    auto result = Z3Verify(cob_coeffs, *expr, vars, 2, 64);
    EXPECT_TRUE(result.equivalent);
}

// Non-affine: x | y = x + y - (x & y)
TEST(Z3VerifierTest, NonAffineOrEquivalent) {
    // CoB of x | y: [0, 1, 1, -1 mod 2^64]
    std::vector< uint64_t > cob_coeffs = { 0, 1, 1, UINT64_MAX };
    auto expr                          = Expr::BitwiseOr(Expr::Variable(0), Expr::Variable(1));
    std::vector< std::string > vars    = { "x", "y" };

    auto result = Z3Verify(cob_coeffs, *expr, vars, 2, 64);
    EXPECT_TRUE(result.equivalent);
}

// Non-affine: x ^ y = x + y - 2*(x & y)
TEST(Z3VerifierTest, NonAffineXorEquivalent) {
    // CoB of x ^ y: [0, 1, 1, -2 mod 2^64]
    std::vector< uint64_t > cob_coeffs = { 0, 1, 1, UINT64_MAX - 1 };
    auto expr                          = Expr::BitwiseXor(Expr::Variable(0), Expr::Variable(1));
    std::vector< std::string > vars    = { "x", "y" };

    auto result = Z3Verify(cob_coeffs, *expr, vars, 2, 64);
    EXPECT_TRUE(result.equivalent);
}

// Non-affine mismatch: CoB of x & y vs x | y
TEST(Z3VerifierTest, NonAffineNonEquivalent) {
    std::vector< uint64_t > cob_coeffs = { 0, 0, 0, 1 }; // x & y
    auto expr                          = Expr::BitwiseOr(Expr::Variable(0), Expr::Variable(1));
    std::vector< std::string > vars    = { "x", "y" };

    auto result = Z3Verify(cob_coeffs, *expr, vars, 2, 64);
    EXPECT_FALSE(result.equivalent);
}

// 1-bit bitwidth
TEST(Z3VerifierTest, Bitwidth1Equivalent) {
    // At 1-bit: x + y mod 2 = x ^ y, CoB coeffs [0, 1, 1, 0]
    std::vector< uint64_t > cob_coeffs = { 0, 1, 1, 0 };
    auto expr                          = Expr::BitwiseXor(Expr::Variable(0), Expr::Variable(1));
    std::vector< std::string > vars    = { "x", "y" };

    auto result = Z3Verify(cob_coeffs, *expr, vars, 2, 1);
    EXPECT_TRUE(result.equivalent);
}

// Expr-to-Expr: identical expressions are equivalent
TEST(Z3VerifierTest, ExprEquivalenceIdentical) {
    auto e1     = Expr::BitwiseAnd(Expr::Variable(0), Expr::Constant(0xFF));
    auto e2     = Expr::BitwiseAnd(Expr::Variable(0), Expr::Constant(0xFF));
    auto result = Z3VerifyExprs(
        *e1, *e2, { "x" }, 64,
        Z3VerificationSettings{ .timeout_ms          = 1000,
                                .unknown_result_mode = Z3UnknownResultMode::kFail }
    );
    EXPECT_TRUE(result.equivalent);
}

// Expr-to-Expr: x & 0xFF != x on general 64-bit inputs
TEST(Z3VerifierTest, ExprNonEquivalence) {
    auto e1     = Expr::BitwiseAnd(Expr::Variable(0), Expr::Constant(0xFF));
    auto e2     = Expr::Variable(0);
    auto result = Z3VerifyExprs(
        *e1, *e2, { "x" }, 64,
        Z3VerificationSettings{ .timeout_ms          = 1000,
                                .unknown_result_mode = Z3UnknownResultMode::kTreatAsEquivalent }
    );
    EXPECT_FALSE(result.equivalent);
}

// Four variables
TEST(Z3VerifierTest, FourVarAffine) {
    // x + 2*y + 3*z + 4*w
    std::vector< uint64_t > cob_coeffs(16, 0);
    cob_coeffs[1] = 1; // x
    cob_coeffs[2] = 2; // y
    cob_coeffs[4] = 3; // z
    cob_coeffs[8] = 4; // w
    auto expr     = Expr::Add(
        Expr::Add(
            Expr::Add(Expr::Variable(0), Expr::Mul(Expr::Constant(2), Expr::Variable(1))),
            Expr::Mul(Expr::Constant(3), Expr::Variable(2))
        ),
        Expr::Mul(Expr::Constant(4), Expr::Variable(3))
    );
    std::vector< std::string > vars = { "x", "y", "z", "w" };

    auto result = Z3Verify(cob_coeffs, *expr, vars, 4, 64);
    EXPECT_TRUE(result.equivalent);
}

// A shift by the width or more is 0 in every reading of an Expr (`ModShr`), and
// the backends have to agree: an amount written as a `bitwidth`-bit numeral
// would wrap round, and `x >> 17` at four bits would be read as `x >> 1`.
TEST(Z3VerifierTest, ShiftByWidthOrMoreIsZero) {
    auto shifted = Expr::LogicalShr(Expr::Variable(0), 17);
    auto zero    = Expr::Constant(0);
    auto result  = Z3VerifyExprs(
        *shifted, *zero, { "x" }, 4,
        Z3VerificationSettings{ .timeout_ms          = 1000,
                                .unknown_result_mode = Z3UnknownResultMode::kFail }
    );
    EXPECT_TRUE(result.equivalent);
    EXPECT_FALSE(result.unknown);
}

// A tree over one value that takes sums apart with masks, around a product by a dense
// constant (0x3FFFFFFFFFFFFFFE, 61 bits set): it is `x ^ k`. Bit-blasted as an adder per set
// bit, the product leaves the question unanswered whatever the budget; written as the shifts
// its non-adjacent form names, `(x << 62) - (x << 1)`, it is answered at once.
namespace {

    // The tree of `DenseConstantProductProved`, and the `x ^ k` it is.
    std::pair< std::unique_ptr< Expr >, std::unique_ptr< Expr > > DenseProductTree() {
        const auto x   = [] { return Expr::Variable(0); };
        const auto k   = [](uint64_t v) { return Expr::Constant(v); };
        const auto sub = [](std::unique_ptr< Expr > a, std::unique_ptr< Expr > b) {
            return Expr::Add(std::move(a), Expr::Negate(std::move(b)));
        };
        auto masked = Expr::BitwiseAnd(x(), k(3829533694005038248ULL));
        auto low    = Expr::BitwiseXor(CloneExpr(*masked), k(2379048531182044168ULL));
        auto high   = Expr::BitwiseXor(std::move(masked), k(static_cast< uint64_t >(-2379048531182044169LL)));
        auto other  = Expr::BitwiseXor(Expr::BitwiseAnd(x(), k(782152324422349655ULL)), k(183029263056802305ULL));
        auto scaled = Expr::Add(
            sub(Expr::Mul(CloneExpr(*low), k(4611686018427387902ULL)), std::move(other)), k(4611686018427387902ULL)
        );
        auto carry = sub(
            Expr::Add(Expr::BitwiseAnd(x(), k(static_cast< uint64_t >(-4012562957061840554LL))), k(183029263056802306ULL)),
            Expr::BitwiseAnd(x(), k(183029263056802305ULL))
        );
        auto doubled  = Expr::Add(Expr::Mul(CloneExpr(*low), k(2)), std::move(carry));
        auto original = sub(
            Expr::BitwiseAnd(std::move(scaled), std::move(low)), Expr::BitwiseAnd(std::move(doubled), std::move(high))
        );
        return { std::move(original), Expr::BitwiseXor(x(), k(static_cast< uint64_t >(-2562077794238846474LL))) };
    }

} // namespace

// Both encodings that write the dense product as its non-adjacent form prove the
// tree; the answer never depends on the encoding, only whether there is one in
// time: under kPlain an answer, if any comes, is the same.
TEST(Z3VerifierTest, DenseConstantProductUnderEachEncoding) {
    for (const auto encoding : { ConstantProductEncoding::kPlain, ConstantProductEncoding::kDense,
                                 ConstantProductEncoding::kRelated })
    {
        auto [original, simplified] = DenseProductTree();
        Z3VerificationSettings settings;
        settings.timeout_ms        = encoding == ConstantProductEncoding::kPlain ? 500 : 2000;
        settings.constant_products = encoding;
        const auto result = Z3VerifyExprs(*original, *simplified, { "x" }, 64, settings);
        if (encoding == ConstantProductEncoding::kPlain) {
            EXPECT_TRUE(result.unknown || result.equivalent);
        } else {
            EXPECT_TRUE(result.equivalent) << static_cast< int >(encoding);
            EXPECT_FALSE(result.unknown) << static_cast< int >(encoding);
        }
    }
}

TEST(Z3VerifierTest, DenseConstantProductProved) {
    const auto x   = [] { return Expr::Variable(0); };
    const auto k   = [](uint64_t v) { return Expr::Constant(v); };
    const auto sub = [](std::unique_ptr< Expr > a, std::unique_ptr< Expr > b) {
        return Expr::Add(std::move(a), Expr::Negate(std::move(b)));
    };
    auto masked   = Expr::BitwiseAnd(x(), k(3829533694005038248ULL));
    auto low      = Expr::BitwiseXor(CloneExpr(*masked), k(2379048531182044168ULL));
    auto high     = Expr::BitwiseXor(std::move(masked), k(static_cast< uint64_t >(-2379048531182044169LL)));
    auto other    = Expr::BitwiseXor(Expr::BitwiseAnd(x(), k(782152324422349655ULL)), k(183029263056802305ULL));
    auto scaled   = Expr::Add(
        sub(Expr::Mul(CloneExpr(*low), k(4611686018427387902ULL)), std::move(other)), k(4611686018427387902ULL)
    );
    auto carry    = sub(
        Expr::Add(Expr::BitwiseAnd(x(), k(static_cast< uint64_t >(-4012562957061840554LL))), k(183029263056802306ULL)),
        Expr::BitwiseAnd(x(), k(183029263056802305ULL))
    );
    auto doubled  = Expr::Add(Expr::Mul(CloneExpr(*low), k(2)), std::move(carry));
    auto original = sub(
        Expr::BitwiseAnd(std::move(scaled), std::move(low)), Expr::BitwiseAnd(std::move(doubled), std::move(high))
    );
    auto simplified = Expr::BitwiseXor(x(), k(static_cast< uint64_t >(-2562077794238846474LL)));
    Z3VerificationSettings settings;
    settings.timeout_ms = 2000;
    const auto result   = Z3VerifyExprs(*original, *simplified, { "x" }, 64, settings);
    EXPECT_TRUE(result.equivalent);
    EXPECT_FALSE(result.unknown);
}

namespace {

    uint64_t OddInverse(uint64_t k) {
        uint64_t inverse = k; // right to 3 bits for an odd k; each step doubles that
        for (int step = 0; step < 5; ++step) {
            inverse *= 2 - k * inverse;
        }
        return inverse;
    }

    // `((x·k - d) & (d - x·k)) - 1 < 0`: the lowest set bit of `x·k - d`, less one,
    // is negative only when there is none, so the test reads `x·k == d`. The
    // second product is by `-k`, as an optimiser writes `d - x·k`.
    std::unique_ptr< Expr > ZeroTestOverOppositeProducts(uint64_t k, uint64_t d) {
        const auto x   = [] { return Expr::Variable(0); };
        const auto c   = [](uint64_t v) { return Expr::Constant(v); };
        auto low       = Expr::Add(Expr::Mul(x(), c(k)), c(0 - d));
        auto high      = Expr::Add(Expr::Mul(x(), c(0 - k)), c(d));
        auto lowestBit = Expr::BitwiseAnd(std::move(low), std::move(high));
        return Expr::CmpSlt(Expr::Add(std::move(lowestBit), c(~uint64_t{ 0 })), c(0));
    }

} // namespace

// One value multiplied by `k` and by `-k`: each product built on its own is a
// circuit the solver cannot relate to the other, and this identity stayed
// `unknown` past a minute; built on one shared product it is proved at once.
TEST(Z3VerifierTest, ZeroTestOverOppositeProductsProved) {
    const uint64_t k = 1099511628211ULL;
    const uint64_t d = 358500389574113596ULL;
    auto original    = ZeroTestOverOppositeProducts(k, d);
    auto simplified  = Expr::CmpEq(Expr::Variable(0), Expr::Constant(d * OddInverse(k)));
    Z3VerificationSettings settings;
    settings.timeout_ms = 2000;
    const auto result   = Z3VerifyExprs(*original, *simplified, { "x" }, 64, settings);
    EXPECT_TRUE(result.equivalent);
    EXPECT_FALSE(result.unknown);
}

// Sharing the product changes the circuit, not the question: a wrong root is
// still refuted.
// Every encoding answers the zero test the same way when it answers: only
// kRelated, which builds the two products on one, is asked to answer in time.
TEST(Z3VerifierTest, ZeroTestOverOppositeProductsUnderEachEncoding) {
    const uint64_t k = 1099511628211ULL;
    const uint64_t d = 358500389574113596ULL;
    for (const auto encoding : { ConstantProductEncoding::kPlain, ConstantProductEncoding::kDense,
                                 ConstantProductEncoding::kRelated })
    {
        for (const uint64_t offset : { uint64_t{ 0 }, uint64_t{ 1 } }) {
            auto original   = ZeroTestOverOppositeProducts(k, d);
            auto simplified = Expr::CmpEq(Expr::Variable(0), Expr::Constant(d * OddInverse(k) + offset));
            Z3VerificationSettings settings;
            settings.timeout_ms        = encoding == ConstantProductEncoding::kRelated ? 2000 : 300;
            settings.constant_products = encoding;
            const auto result = Z3VerifyExprs(*original, *simplified, { "x" }, 64, settings);
            if (!result.unknown) {
                EXPECT_EQ(result.equivalent, offset == 0) << static_cast< int >(encoding);
            }
            if (encoding == ConstantProductEncoding::kRelated) {
                EXPECT_FALSE(result.unknown);
            }
        }
    }
}

TEST(Z3VerifierTest, ZeroTestOverOppositeProductsWrongRootRefuted) {
    const uint64_t k = 1099511628211ULL;
    const uint64_t d = 358500389574113596ULL;
    auto original    = ZeroTestOverOppositeProducts(k, d);
    auto simplified  = Expr::CmpEq(Expr::Variable(0), Expr::Constant(d * OddInverse(k) + 1));
    Z3VerificationSettings settings;
    settings.timeout_ms = 2000;
    const auto result   = Z3VerifyExprs(*original, *simplified, { "x" }, 64, settings);
    EXPECT_FALSE(result.equivalent);
    EXPECT_FALSE(result.unknown);
}
