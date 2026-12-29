#include "cobra/core/ShiftLifting.h"

#include "cobra/core/BitWidth.h"
#include "cobra/core/Expr.h"
#include "cobra/core/ExprCost.h"
#include "cobra/core/ExprUtils.h"
#include "cobra/core/SignatureEval.h"
#include "cobra/core/Simplifier.h"

#include <gtest/gtest.h>

#include <algorithm>
#include <chrono>
#include <random>
#include <vector>

using namespace cobra;

namespace {

    std::unique_ptr< Expr > Var(uint32_t index) { return Expr::Variable(index); }
    std::unique_ptr< Expr > Const(uint64_t value) { return Expr::Constant(value); }

    // ((x + y + ((x ^ y) & 1)) >> 1) + ((x ^ y) >> 1): x | y below the top bit.
    std::unique_ptr< Expr > OrIdentity(std::unique_ptr< Expr > x, std::unique_ptr< Expr > y) {
        auto d   = Expr::BitwiseXor(CloneExpr(*x), CloneExpr(*y));
        auto c   = Expr::BitwiseAnd(CloneExpr(*d), Const(1));
        auto sum = Expr::Add(Expr::Add(std::move(x), std::move(y)), std::move(c));
        auto avg = Expr::LogicalShr(std::move(sum), 1);
        auto d1  = Expr::LogicalShr(std::move(d), 1);
        return Expr::Add(std::move(avg), std::move(d1));
    }

    // The same less (x ^ y): x & y below the top bit.
    std::unique_ptr< Expr > AndIdentity(std::unique_ptr< Expr > x, std::unique_ptr< Expr > y) {
        auto d = Expr::BitwiseXor(CloneExpr(*x), CloneExpr(*y));
        return Expr::Add(OrIdentity(std::move(x), std::move(y)), Expr::Negate(std::move(d)));
    }

    uint64_t Eval(const Expr &expr, const std::vector< uint64_t > &inputs, uint32_t bitwidth) {
        return Evaluator::FromExpr(expr, bitwidth)(inputs);
    }

    // The outcome's expression evaluated in the space of `vars`.
    uint64_t EvalOutcome(
        const SimplifyOutcome &outcome, const std::vector< std::string > &vars,
        const std::vector< uint64_t > &inputs, uint32_t bitwidth
    ) {
        auto expr = CloneExpr(*outcome.expr);
        if (!outcome.real_vars.empty()) {
            auto support = TryBuildVarSupport(vars, outcome.real_vars);
            EXPECT_TRUE(support.has_value());
            RemapVarIndices(*expr, *support);
        }
        return Eval(*expr, inputs, bitwidth);
    }

    std::vector< uint64_t > RandomInputs(std::mt19937_64 &rng, size_t count, uint32_t bitwidth) {
        std::vector< uint64_t > inputs(count);
        for (auto &value : inputs) { value = rng() & Bitmask(bitwidth); }
        return inputs;
    }

    Options MaskedOptions(uint32_t bitwidth, uint64_t mask) {
        Options opts;
        opts.bitwidth      = bitwidth;
        opts.max_vars      = 16;
        opts.spot_check    = true;
        opts.demanded_mask = mask;
        return opts;
    }

} // namespace

TEST(ShiftLiftingTest, DemandedWidthIsOnePastTheHighestBit) {
    EXPECT_EQ(DemandedWidth(0x8000, 32), 16U);
    EXPECT_EQ(DemandedWidth(0xFFFF, 32), 16U);
    EXPECT_EQ(DemandedWidth(1, 32), 1U);
    EXPECT_EQ(DemandedWidth(0, 32), 0U);
    EXPECT_EQ(DemandedWidth(UINT64_MAX, 32), 32U);
    EXPECT_EQ(DemandedWidth(UINT64_MAX, 64), 64U);
}

TEST(ShiftLiftingTest, ShiftOverAnAtomIsNotOverArithmetic) {
    auto atom = Expr::LogicalShr(Expr::BitwiseAnd(Var(0), Var(1)), 2);
    EXPECT_TRUE(IsBitwiseAtom(*atom));
    EXPECT_FALSE(HasShiftOverArithmetic(*atom));

    auto sum = Expr::LogicalShr(Expr::Add(Var(0), Var(1)), 1);
    EXPECT_FALSE(IsBitwiseAtom(*sum));
    EXPECT_TRUE(HasShiftOverArithmetic(*sum));
    EXPECT_TRUE(HasShiftOverArithmetic(*Expr::BitwiseXor(CloneExpr(*sum), Var(2))));
}

TEST(ShiftLiftingTest, LiftedExpressionIsTheScaledOriginal) {
    auto expr   = AndIdentity(Var(0), Var(1));
    auto lifted = LiftShifts(*expr, 32);
    ASSERT_TRUE(lifted.has_value());
    EXPECT_EQ(lifted->shift, 1U);
    EXPECT_FALSE(HasShiftOverArithmetic(*lifted->scaled));
    EXPECT_FALSE(ContainsType(*lifted->scaled, Expr::Kind::kShr));

    std::mt19937_64 rng(11);
    for (int sample = 0; sample < 256; ++sample) {
        const auto inputs = RandomInputs(rng, 2, 32);
        EXPECT_EQ(
            Eval(*lifted->scaled, inputs, 32), ModMul(2, Eval(*expr, inputs, 32), 32)
        );
    }
}

TEST(ShiftLiftingTest, LiftDeclinesWhatItCannotScale) {
    // Nothing to lift.
    EXPECT_FALSE(LiftShifts(*Expr::LogicalShr(Var(0), 3), 32).has_value());
    // A sum shifted by more than one: its remainder is no bitwise atom.
    EXPECT_FALSE(LiftShifts(*Expr::LogicalShr(Expr::Add(Var(0), Var(1)), 2), 32).has_value());
    // A shift over a shift over a sum.
    auto nested = Expr::LogicalShr(
        Expr::Add(Expr::LogicalShr(Expr::Add(Var(0), Var(1)), 1), Var(2)), 1
    );
    EXPECT_FALSE(LiftShifts(*nested, 32).has_value());
    // Such a shift under a bitwise operator.
    auto under = Expr::BitwiseXor(Expr::LogicalShr(Expr::Add(Var(0), Var(1)), 1), Var(2));
    EXPECT_FALSE(LiftShifts(*under, 32).has_value());
}

TEST(ShiftLiftingTest, DivideByPowerOfTwoIsStructural) {
    auto doubled = Expr::Mul(Const(2), Expr::BitwiseAnd(Var(0), Var(1)));
    auto half    = DivideByPowerOfTwo(*doubled, 1, 32);
    ASSERT_TRUE(half != nullptr);
    EXPECT_EQ(half->kind, Expr::Kind::kAnd);

    // -2 * a + 4 divides to -a + 2, as a signed quotient.
    auto sum = Expr::Add(Expr::Mul(Const(Bitmask(32) - 1), Var(0)), Const(4));
    auto q   = DivideByPowerOfTwo(*sum, 1, 32);
    ASSERT_TRUE(q != nullptr);
    std::mt19937_64 rng(5);
    for (int sample = 0; sample < 64; ++sample) {
        const auto inputs = RandomInputs(rng, 1, 32);
        EXPECT_EQ(Eval(*q, inputs, 32), ModAdd(ModNeg(inputs[0], 32), 2, 32));
    }

    // A coefficient of one carries no factor of two.
    EXPECT_TRUE(DivideByPowerOfTwo(*Expr::BitwiseAnd(Var(0), Var(1)), 1, 32) == nullptr);
    EXPECT_TRUE(DivideByPowerOfTwo(*Expr::Add(std::move(doubled), Var(0)), 1, 32) == nullptr);
}

// An answer found in a narrower ring spells `-2` as `2^width - 2`. Read as
// signed at that width it divides to `-1`, not to the large coefficient the
// full width makes of it - the same value on the bits that are meant.
TEST(ShiftLiftingTest, DivideByPowerOfTwoReadsTheExactWidthAsSigned) {
    auto narrow = Expr::Mul(Const(0xFE), Var(0));
    auto q      = DivideByPowerOfTwo(*narrow, 1, 64, 8);
    ASSERT_TRUE(q != nullptr);
    EXPECT_EQ(Render(*q, { "a" }, 64), "-a");
    std::mt19937_64 rng(7);
    for (int sample = 0; sample < 64; ++sample) {
        const auto inputs = RandomInputs(rng, 1, 64);
        EXPECT_EQ(Eval(*q, inputs, 64) & 0x7F, ModNeg(inputs[0], 64) & 0x7F);
    }
}

// A complement over a shifted sum is `-E - 1`, and a product scales through
// the factor that holds the shift: both lift, to twice the original.
TEST(ShiftLiftingTest, LiftReadsComplementsAndProducts) {
    const auto halved = [] { return Expr::LogicalShr(Expr::Add(Var(0), Var(1)), 1); };
    std::vector< std::unique_ptr< Expr > > exprs;
    exprs.push_back(Expr::Add(Expr::BitwiseNot(halved()), Var(2)));
    exprs.push_back(Expr::Mul(halved(), Var(2)));
    exprs.push_back(Expr::Mul(Var(2), Expr::BitwiseNot(halved())));
    std::mt19937_64 rng(13);
    for (const auto &expr : exprs) {
        auto lifted = LiftShifts(*expr, 32);
        ASSERT_TRUE(lifted.has_value()) << Render(*expr, { "x", "y", "z" }, 32);
        EXPECT_EQ(lifted->shift, 1U);
        EXPECT_FALSE(HasShiftOverArithmetic(*lifted->scaled));
        for (int sample = 0; sample < 256; ++sample) {
            const auto inputs = RandomInputs(rng, 3, 32);
            EXPECT_EQ(Eval(*lifted->scaled, inputs, 32), ModMul(2, Eval(*expr, inputs, 32), 32))
                << Render(*expr, { "x", "y", "z" }, 32);
        }
    }
    // Both factors shifted: scaling would have to reach into both.
    EXPECT_FALSE(LiftShifts(*Expr::Mul(halved(), halved()), 32).has_value());
}

// The factor of two may sit inside the operand of an odd coefficient, or be
// the cleared low bits of a mask.
TEST(ShiftLiftingTest, DivideByPowerOfTwoReachesIntoOperandsAndMasks) {
    auto nested   = Expr::Mul(Const(3), Expr::Mul(Const(2), Var(0)));
    auto masked   = Expr::BitwiseAnd(Expr::BitwiseXor(Var(0), Var(1)), Const(0xF0));
    auto q_nested = DivideByPowerOfTwo(*nested, 1, 32);
    auto q_masked = DivideByPowerOfTwo(*masked, 4, 32);
    ASSERT_TRUE(q_nested != nullptr);
    ASSERT_TRUE(q_masked != nullptr);
    std::mt19937_64 rng(17);
    for (int sample = 0; sample < 256; ++sample) {
        const auto inputs = RandomInputs(rng, 2, 32);
        EXPECT_EQ(ModMul(2, Eval(*q_nested, inputs, 32), 32), Eval(*nested, inputs, 32));
        EXPECT_EQ(ModMul(16, Eval(*q_masked, inputs, 32), 32), Eval(*masked, inputs, 32));
    }
    // A mask with a low bit set carries no factor of sixteen.
    EXPECT_TRUE(DivideByPowerOfTwo(*Expr::BitwiseAnd(Var(0), Const(0xF8)), 4, 32) == nullptr);
}

TEST(ShiftLiftingTest, DemandedMaskRecoversTheAndIdentity) {
    const std::vector< std::string > vars = { "x", "y" };
    auto expr = AndIdentity(Var(0), Var(1));
    auto sig  = EvaluateBooleanSignature(*expr, 2, 32);

    auto result = Simplify(sig, vars, expr.get(), MaskedOptions(32, 0x7FFFFFFF));
    ASSERT_TRUE(result.has_value());
    ASSERT_EQ(result->kind, SimplifyOutcome::Kind::kSimplified);
    EXPECT_TRUE(result->verified);
    EXPECT_FALSE(ContainsType(*result->expr, Expr::Kind::kShr));
    EXPECT_FALSE(ContainsType(*result->expr, Expr::Kind::kAdd));

    std::mt19937_64 rng(3);
    for (int sample = 0; sample < 256; ++sample) {
        const auto inputs = RandomInputs(rng, 2, 32);
        EXPECT_EQ(
            EvalOutcome(*result, vars, inputs, 32) & 0x7FFFFFFF, (inputs[0] & inputs[1]) & 0x7FFFFFFF
        );
    }
}

TEST(ShiftLiftingTest, DemandedMaskRecoversTheOrIdentity) {
    const std::vector< std::string > vars = { "x", "y" };
    auto expr = OrIdentity(Var(0), Var(1));
    auto sig  = EvaluateBooleanSignature(*expr, 2, 32);

    auto result = Simplify(sig, vars, expr.get(), MaskedOptions(32, 0xFFFF));
    ASSERT_TRUE(result.has_value());
    ASSERT_EQ(result->kind, SimplifyOutcome::Kind::kSimplified);
    EXPECT_FALSE(ContainsType(*result->expr, Expr::Kind::kShr));

    std::mt19937_64 rng(9);
    for (int sample = 0; sample < 256; ++sample) {
        const auto inputs = RandomInputs(rng, 2, 32);
        EXPECT_EQ(EvalOutcome(*result, vars, inputs, 32) & 0xFFFF, (inputs[0] | inputs[1]) & 0xFFFF);
    }
}

TEST(ShiftLiftingTest, EveryBitDemandedLeavesTheTopBitAlone) {
    // At full width the identity is not x & y - the top bit carries the sum's
    // overflow - and whatever comes back has to agree with it everywhere.
    const std::vector< std::string > vars = { "x", "y" };
    auto expr = AndIdentity(Var(0), Var(1));
    auto sig  = EvaluateBooleanSignature(*expr, 2, 32);

    Options opts;
    opts.bitwidth = 32;
    auto result   = Simplify(sig, vars, expr.get(), opts);
    ASSERT_TRUE(result.has_value());
    if (result->kind == SimplifyOutcome::Kind::kSimplified) {
        std::mt19937_64 rng(17);
        for (int sample = 0; sample < 256; ++sample) {
            const auto inputs = RandomInputs(rng, 2, 32);
            EXPECT_EQ(EvalOutcome(*result, vars, inputs, 32), Eval(*expr, inputs, 32));
        }
    }
}

TEST(ShiftLiftingTest, RootMaskOverShiftsIsSolved) {
    // (identity) & 0xFFFF: the mask is written in the expression, and the
    // shifts under it are lifted.
    const std::vector< std::string > vars = { "x", "y" };
    auto expr = Expr::BitwiseAnd(AndIdentity(Var(0), Var(1)), Const(0xFFFF));
    auto sig  = EvaluateBooleanSignature(*expr, 2, 32);

    Options opts;
    opts.bitwidth = 32;
    auto result   = Simplify(sig, vars, expr.get(), opts);
    ASSERT_TRUE(result.has_value());
    ASSERT_EQ(result->kind, SimplifyOutcome::Kind::kSimplified);
    EXPECT_FALSE(ContainsType(*result->expr, Expr::Kind::kShr));

    std::mt19937_64 rng(23);
    for (int sample = 0; sample < 256; ++sample) {
        const auto inputs = RandomInputs(rng, 2, 32);
        EXPECT_EQ(EvalOutcome(*result, vars, inputs, 32), Eval(*expr, inputs, 32));
    }
}

TEST(ShiftLiftingTest, ShiftedAtomIsReadAsItsOwnVariable) {
    // The lane a flag chain computes in: one operand of the identity reads a
    // variable through a shift, which over the Boolean points is invisible.
    const std::vector< std::string > vars = { "a", "b", "c" };
    auto x = Expr::BitwiseXor(Var(0), Const(11218));
    auto y = Expr::BitwiseXor(
        Expr::BitwiseXor(
            Expr::BitwiseXor(Expr::LogicalShr(Var(1), 16), Const(27091)),
            Expr::BitwiseAnd(Var(2), Const(0xFFFF))
        ),
        Const(25205)
    );
    auto expr = AndIdentity(std::move(x), std::move(y));
    auto sig  = EvaluateBooleanSignature(*expr, 3, 32);

    auto lifted = LiftShifts(*expr, 32);
    ASSERT_TRUE(lifted.has_value());
    auto result = Simplify(sig, vars, expr.get(), MaskedOptions(32, 0x8000));
    ASSERT_TRUE(result.has_value());
    ASSERT_EQ(result->kind, SimplifyOutcome::Kind::kSimplified)
        << result->diag.reason << "\nscaled: " << Render(*lifted->scaled, vars);
    EXPECT_FALSE(ContainsType(*result->expr, Expr::Kind::kAdd));

    std::mt19937_64 rng(29);
    for (int sample = 0; sample < 256; ++sample) {
        const auto inputs = RandomInputs(rng, 3, 32);
        EXPECT_EQ(
            EvalOutcome(*result, vars, inputs, 32) & 0x8000, Eval(*expr, inputs, 32) & 0x8000
        );
    }
}

TEST(PartitionTranslationTest, ConstantsMovingBetweenOperandsAreOneAnd) {
    // `(a ^ 11218) + (b ^ 25205) - (a ^ b ^ 18855)`: the add-and-xor identity
    // over decorated operands, with the xor of the two decorations already
    // folded into one constant, as an optimizer leaves it. There is no
    // `(a ^ 11218) ^ (b ^ 25205)` left to match; per bit it is still
    // `2 * (a & b)` read through the constants' bits.
    const std::vector< std::string > vars = { "a", "b" };
    auto expr = Expr::Add(
        Expr::Add(
            Expr::BitwiseXor(Var(0), Const(11218)), Expr::BitwiseXor(Var(1), Const(25205))
        ),
        Expr::Negate(Expr::BitwiseXor(Expr::BitwiseXor(Var(0), Var(1)), Const(18855)))
    );
    auto sig = EvaluateBooleanSignature(*expr, 2, 32);

    Options opts;
    opts.bitwidth = 32;
    auto result   = Simplify(sig, vars, expr.get(), opts);
    ASSERT_TRUE(result.has_value());
    ASSERT_EQ(result->kind, SimplifyOutcome::Kind::kSimplified);
    EXPECT_FALSE(ContainsType(*result->expr, Expr::Kind::kAdd))
        << Render(*result->expr, result->real_vars);

    std::mt19937_64 rng(31);
    for (int sample = 0; sample < 256; ++sample) {
        const auto inputs = RandomInputs(rng, 2, 32);
        EXPECT_EQ(EvalOutcome(*result, vars, inputs, 32), Eval(*expr, inputs, 32));
    }
}

TEST(PartitionTranslationTest, MaskedOperandIsAClearedVariable) {
    // `a + (b & 0xFFFF) - (a ^ (b & 0xFFFF))` is `2 * (a & b & 0xFFFF)`: the
    // same slice on every bit, with `b` cleared above the mask.
    const std::vector< std::string > vars = { "a", "b" };
    auto masked = [] { return Expr::BitwiseAnd(Var(1), Const(0xFFFF)); };
    auto expr   = Expr::Add(
        Expr::Add(Var(0), masked()), Expr::Negate(Expr::BitwiseXor(Var(0), masked()))
    );
    auto sig = EvaluateBooleanSignature(*expr, 2, 32);

    Options opts;
    opts.bitwidth = 32;
    auto result   = Simplify(sig, vars, expr.get(), opts);
    ASSERT_TRUE(result.has_value());
    ASSERT_EQ(result->kind, SimplifyOutcome::Kind::kSimplified);
    EXPECT_FALSE(ContainsType(*result->expr, Expr::Kind::kXor))
        << Render(*result->expr, result->real_vars);

    std::mt19937_64 rng(37);
    for (int sample = 0; sample < 256; ++sample) {
        const auto inputs = RandomInputs(rng, 2, 32);
        EXPECT_EQ(EvalOutcome(*result, vars, inputs, 32), Eval(*expr, inputs, 32));
    }
}

TEST(PartitionTranslationTest, LaneWithFoldedConstantsIsTheAndOfItsOperands) {
    // The lane the flag chain computes its overflow bit in, as the
    // optimizer leaves it: the carry-in and the `x ^ y` it shifts are written
    // over the variables with the two operands' constants folded together,
    // and one operand reads a variable through a shift. On the low 16 bits it
    // is `x & y`.
    const std::vector< std::string > vars = { "a", "b", "c" };
    auto x = [] { return Expr::BitwiseXor(Var(0), Const(11218)); };
    auto w = [] {
        return Expr::BitwiseXor(
            Expr::BitwiseXor(Expr::LogicalShr(Var(1), 16), Const(27091)),
            Expr::BitwiseAnd(Var(2), Const(0xFFFF))
        );
    };
    auto y     = [&] { return Expr::BitwiseXor(w(), Const(25205)); };
    auto d     = [&] { return Expr::BitwiseXor(Expr::BitwiseXor(w(), Var(0)), Const(18855)); };
    auto carry = [&] {
        return Expr::BitwiseXor(
            Expr::BitwiseAnd(
                Expr::BitwiseXor(
                    Expr::BitwiseXor(
                        Expr::BitwiseXor(Expr::LogicalShr(Var(1), 16), Const(27091)), Var(2)
                    ),
                    Var(0)
                ),
                Const(1)
            ),
            Const(1)
        );
    };
    auto sum  = Expr::Add(Expr::Add(x(), y()), carry());
    auto avg  = Expr::LogicalShr(std::move(sum), 1);
    auto expr = Expr::Add(
        std::move(avg), Expr::Add(Expr::LogicalShr(d(), 1), Expr::Negate(d()))
    );
    auto sig = EvaluateBooleanSignature(*expr, 3, 32);

    auto result = Simplify(sig, vars, expr.get(), MaskedOptions(32, 0xFFFF));
    ASSERT_TRUE(result.has_value());
    ASSERT_EQ(result->kind, SimplifyOutcome::Kind::kSimplified);
    EXPECT_FALSE(ContainsType(*result->expr, Expr::Kind::kAdd))
        << Render(*result->expr, result->real_vars);

    std::mt19937_64 rng(41);
    for (int sample = 0; sample < 256; ++sample) {
        const auto inputs = RandomInputs(rng, 3, 32);
        EXPECT_EQ(
            EvalOutcome(*result, vars, inputs, 32) & 0xFFFF, Eval(*expr, inputs, 32) & 0xFFFF
        );
        const uint64_t kX = (inputs[0] ^ 11218) & 0xFFFF;
        const uint64_t kY =
            ((inputs[1] >> 16) ^ 27091 ^ (inputs[2] & 0xFFFF) ^ 25205) & 0xFFFF;
        EXPECT_EQ(EvalOutcome(*result, vars, inputs, 32) & 0xFFFF, kX & kY);
    }
}

TEST(ShiftLiftingTest, RewriteExactRcr1HandlesAllCanonicalCarryForms) {
    // 1) `or(lshr(a + b, 1), -(a + b <u b) & (1<<63))` -> `(a & b) + ((a ^ b) >>u 1)`.
    auto make_top_select = [](std::unique_ptr< Expr > cond) {
        return Expr::BitwiseAnd(Expr::Negate(std::move(cond)), Const(uint64_t{ 1 } << 63));
    };
    {
        auto sum   = Expr::Add(Var(0), Var(1));
        auto carry = Expr::CmpUlt(CloneExpr(*sum), Var(1));
        auto rcr   = Expr::BitwiseOr(Expr::LogicalShr(std::move(sum), 1), make_top_select(std::move(carry)));
        auto rw    = RewriteExactRcr1(*rcr, 64);
        ASSERT_NE(rw, nullptr);
        EXPECT_FALSE(ContainsComparison(*rw));
        std::mt19937_64 rng(101);
        for (int i = 0; i < 256; ++i) {
            const auto in = RandomInputs(rng, 2, 64);
            EXPECT_EQ(Eval(*rw, in, 64), Eval(*rcr, in, 64));
        }
    }
    // 2) Canonical `a >u ~C` (written `~C <u a`) with constant `C = 12345`.
    {
        const uint64_t C = 12345;
        auto sum   = Expr::Add(Var(0), Const(C));
        auto carry = Expr::CmpUlt(Const(~C), Var(0));
        auto rcr   = Expr::BitwiseOr(Expr::LogicalShr(std::move(sum), 1), make_top_select(std::move(carry)));
        auto rw    = RewriteExactRcr1(*rcr, 64);
        ASSERT_NE(rw, nullptr);
        EXPECT_FALSE(ContainsComparison(*rw));
        std::mt19937_64 rng(102);
        for (int i = 0; i < 256; ++i) {
            const auto in = RandomInputs(rng, 1, 64);
            EXPECT_EQ(Eval(*rw, in, 64), Eval(*rcr, in, 64));
        }
        // Boundary inputs around ~C.
        for (uint64_t v : { uint64_t{ 0 }, ~C - 1, ~C, ~C + 1, UINT64_MAX }) {
            EXPECT_EQ(Eval(*rw, { v }, 64), Eval(*rcr, { v }, 64));
        }
    }
    // 3) Ceil-average expansion: `or(lshr(a + b + ((a^b)&1), 1), -(~(b <u ~a)) & (1<<63))`
    // -> `(a | b) - lshr(a ^ b, 1)`.
    {
        auto xorb  = Expr::BitwiseXor(Var(0), Var(1));
        auto sum   = Expr::Add(Expr::Add(Var(0), Var(1)), Expr::BitwiseAnd(std::move(xorb), Const(1)));
        auto carry = Expr::BitwiseXor(Expr::CmpUlt(Var(1), Expr::BitwiseNot(Var(0))), Const(1));
        auto rcr   = Expr::BitwiseOr(Expr::LogicalShr(std::move(sum), 1), make_top_select(std::move(carry)));
        auto rw    = RewriteExactRcr1(*rcr, 64);
        ASSERT_NE(rw, nullptr);
        EXPECT_FALSE(ContainsComparison(*rw));
        std::mt19937_64 rng(103);
        for (int i = 0; i < 256; ++i) {
            const auto in = RandomInputs(rng, 2, 64);
            EXPECT_EQ(Eval(*rw, in, 64), Eval(*rcr, in, 64));
        }
    }
}

TEST(ShiftLiftingTest, LowBitRoundingShiftAndUnitStepAverage) {
    // Low-bit rounding shift: `((x + 59378) + (x & 1)) >>u 1 == (x + 59379) >>u 1`.
    {
        const std::vector< std::string > vars = { "x" };
        auto expr = Expr::LogicalShr(
            Expr::Add(Expr::Add(Var(0), Const(59378)), Expr::BitwiseAnd(Var(0), Const(1))), 1
        );
        auto rw = RewriteShiftIdentities(*expr, 1, 64);
        ASSERT_NE(rw, nullptr);
        EXPECT_FALSE(ContainsType(*rw, Expr::Kind::kAnd));
        std::mt19937_64 rng(201);
        for (int i = 0; i < 256; ++i) {
            const auto in = RandomInputs(rng, 1, 64);
            EXPECT_EQ(Eval(*rw, in, 64), Eval(*expr, in, 64));
        }
        // Negative: when constant parity is odd (`59379`), `((x + 59379) + (x & 1)) >>u 1`
        // equals `(x + 59380) >>u 1`? No! For x=0: (59379+0)>>1=29689, (59380)>>1=29690!
        // Verify sound rewrite (either null or exact match on all inputs).
        auto expr_odd = Expr::LogicalShr(
            Expr::Add(Expr::Add(Var(0), Const(59379)), Expr::BitwiseAnd(Var(0), Const(1))), 1
        );
        if (auto rw_odd = RewriteShiftIdentities(*expr_odd, 1, 64)) {
            for (uint64_t v = 0; v < 64; ++v) {
                EXPECT_EQ(Eval(*rw_odd, { v }, 64), Eval(*expr_odd, { v }, 64));
            }
        }
    }
    // Unit-step average: `((y - 1) >>u 1) + (y >>u 1)` == `y - 1` below MSB, and exact at full width.
    {
        auto expr = Expr::Add(
            Expr::LogicalShr(Expr::Add(Var(0), Const(Bitmask(32))), 1),
            Expr::LogicalShr(Var(0), 1)
        );
        auto rw_masked = RewriteShiftIdentities(*expr, 0x7FFFFFFF, 32);
        ASSERT_NE(rw_masked, nullptr);
        EXPECT_FALSE(ContainsType(*rw_masked, Expr::Kind::kShr));
        auto rw_full = RewriteShiftIdentities(*expr, Bitmask(32), 32);
        ASSERT_NE(rw_full, nullptr);
        EXPECT_FALSE(ContainsType(*rw_full, Expr::Kind::kShr));
        for (uint64_t v : { uint64_t{ 0 }, uint64_t{ 1 }, uint64_t{ 2 },
                            uint64_t{ 0x7FFFFFFF }, uint64_t{ 0x80000000 },
                            uint64_t{ 0xFFFFFFFF } }) {
            EXPECT_EQ(Eval(*rw_masked, { v }, 32) & 0x7FFFFFFF, Eval(*expr, { v }, 32) & 0x7FFFFFFF);
            EXPECT_EQ(Eval(*rw_full, { v }, 32), Eval(*expr, { v }, 32));
        }
    }
}

TEST(ShiftLiftingTest, AdjacentBitXorCarryAndScaledSub) {
    // `(((x - 32) >>u 7) ^ ((x - 32) >>u 6))` under demanded mask 1 -> `((x + 32) >>u 7)`.
    {
        const std::vector< std::string > vars = { "x" };
        auto base = Expr::Add(Var(0), Const(0ULL - 32ULL));
        auto expr = Expr::BitwiseXor(
            Expr::LogicalShr(CloneExpr(*base), 7), Expr::LogicalShr(std::move(base), 6)
        );
        auto sig = EvaluateBooleanSignature(*expr, 1, 64);
        auto res = Simplify(sig, vars, expr.get(), MaskedOptions(64, 1));
        ASSERT_TRUE(res.has_value());
        ASSERT_EQ(res->kind, SimplifyOutcome::Kind::kSimplified);
        EXPECT_FALSE(ContainsType(*res->expr, Expr::Kind::kXor));
        std::mt19937_64 rng(301);
        for (int i = 0; i < 256; ++i) {
            const auto in = RandomInputs(rng, 1, 64);
            EXPECT_EQ(EvalOutcome(*res, vars, in, 64) & 1, Eval(*expr, in, 64) & 1);
        }
        // Negative: under mask 3 (2 bits), bit 1 is NOT `(x + 32) >> 7`, so result must still agree on mask 3.
        auto res2 = Simplify(sig, vars, expr.get(), MaskedOptions(64, 3));
        ASSERT_TRUE(res2.has_value());
        if (res2->kind == SimplifyOutcome::Kind::kSimplified) {
            for (int i = 0; i < 256; ++i) {
                const auto in = RandomInputs(rng, 1, 64);
                EXPECT_EQ(EvalOutcome(*res2, vars, in, 64) & 3, Eval(*expr, in, 64) & 3);
            }
        }
    }
    // Deep unshared diamond tree must not trigger exponential recursion in `SolveUnderDemandedMask`.
    {
        const std::vector< std::string > vars = { "x", "y" };
        auto e = Expr::BitwiseXor(Var(0), Var(1));
        for (int level = 0; level < 11; ++level) {
            auto shifted = Expr::LogicalShr(CloneExpr(*e), 1);
            e = Expr::Add(std::move(e), std::move(shifted));
        }
        auto count_nodes = [](const auto &self, const Expr &n) -> size_t {
            size_t total = 1;
            for (const auto &ch : n.children) { total += self(self, *ch); }
            return total;
        };
        EXPECT_GT(count_nodes(count_nodes, *e), 2000U);
        auto sig = EvaluateBooleanSignature(*e, 2, 64);
        const auto start = std::chrono::steady_clock::now();
        auto res = Simplify(sig, vars, e.get(), MaskedOptions(64, 0xFF));
        const auto elapsed_ms = std::chrono::duration_cast< std::chrono::milliseconds >(
            std::chrono::steady_clock::now() - start
        ).count();
        ASSERT_TRUE(res.has_value());
        EXPECT_LT(elapsed_ms, 500) << "Deep tree took " << elapsed_ms << "ms";
    }
}

TEST(ShiftLiftingTest, HalfSubtractorAndHalfAdderShiftDifference) {
    const std::vector< std::string > vars = { "a", "b" };
    auto make_d_sub = []() {
        return Expr::Add(
            Expr::LogicalShr(Expr::BitwiseXor(Var(0), Var(1)), 1),
            Expr::Negate(Expr::LogicalShr(Expr::Add(Var(0), Expr::Negate(Var(1))), 1))
        );
    };
    auto make_d_add = []() {
        return Expr::Add(
            Expr::LogicalShr(Expr::Add(Var(0), Var(1)), 1),
            Expr::Negate(Expr::LogicalShr(Expr::BitwiseXor(Var(0), Var(1)), 1))
        );
    };

    // 1) Exact pilot40-r3 reproducer (`F555D7E662989DE5`):
    //    `(((a ^ b) >>u 1) - ((a - b) >>u 1)) | (a - b)` under MSB-only demand == `a - b`.
    for (uint32_t bw : { 8U, 32U, 64U }) {
        const uint64_t msb = uint64_t{ 1 } << (bw - 1);
        auto expr = Expr::BitwiseOr(make_d_sub(), Expr::Add(Var(0), Expr::Negate(Var(1))));
        auto sig  = EvaluateBooleanSignature(*expr, 2, bw);
        auto res  = Simplify(sig, vars, expr.get(), MaskedOptions(bw, msb));
        ASSERT_TRUE(res.has_value());
        ASSERT_EQ(res->kind, SimplifyOutcome::Kind::kSimplified) << "bw=" << bw;
        EXPECT_FALSE(ContainsType(*res->expr, Expr::Kind::kShr))
            << Render(*res->expr, res->real_vars);
        EXPECT_FALSE(ContainsType(*res->expr, Expr::Kind::kOr))
            << Render(*res->expr, res->real_vars);
        std::mt19937_64 rng(400 + bw);
        for (int i = 0; i < 256; ++i) {
            const auto in = RandomInputs(rng, 2, bw);
            EXPECT_EQ(EvalOutcome(*res, vars, in, bw) & msb, Eval(*expr, in, bw) & msb);
            EXPECT_EQ(
                EvalOutcome(*res, vars, in, bw) & msb,
                ((in[0] - in[1]) & Bitmask(bw)) & msb
            );
        }
    }

    // 2) Add & Sub duals under MSB-only demand:
    //    `D_add & (a + b)` -> `0`, `D_add | (a + b)` -> `(a ^ b) | (a + b)`,
    //    `D_sub ^ (a - b)` -> `(a ^ b) & (a - b)`.
    {
        const uint64_t msb = uint64_t{ 1 } << 63;
        auto expr_zero = Expr::BitwiseAnd(make_d_add(), Expr::Add(Var(0), Var(1)));
        auto res_zero  = Simplify(
            EvaluateBooleanSignature(*expr_zero, 2, 64), vars, expr_zero.get(),
            MaskedOptions(64, msb)
        );
        ASSERT_TRUE(res_zero.has_value());
        ASSERT_EQ(res_zero->kind, SimplifyOutcome::Kind::kSimplified);
        EXPECT_FALSE(ContainsType(*res_zero->expr, Expr::Kind::kShr));
        std::mt19937_64 rng(410);
        for (int i = 0; i < 256; ++i) {
            const auto in = RandomInputs(rng, 2, 64);
            EXPECT_EQ(EvalOutcome(*res_zero, vars, in, 64) & msb, 0ULL);
        }

        auto expr_add_or = Expr::BitwiseOr(make_d_add(), Expr::Add(Var(0), Var(1)));
        auto res_add_or  = Simplify(
            EvaluateBooleanSignature(*expr_add_or, 2, 64), vars, expr_add_or.get(),
            MaskedOptions(64, msb)
        );
        ASSERT_TRUE(res_add_or.has_value());
        ASSERT_EQ(res_add_or->kind, SimplifyOutcome::Kind::kSimplified);
        EXPECT_FALSE(ContainsType(*res_add_or->expr, Expr::Kind::kShr));
        for (int i = 0; i < 256; ++i) {
            const auto in = RandomInputs(rng, 2, 64);
            EXPECT_EQ(
                EvalOutcome(*res_add_or, vars, in, 64) & msb,
                Eval(*expr_add_or, in, 64) & msb
            );
        }

        auto expr_sub_xor = Expr::BitwiseXor(make_d_sub(), Expr::Add(Var(0), Expr::Negate(Var(1))));
        auto res_sub_xor  = Simplify(
            EvaluateBooleanSignature(*expr_sub_xor, 2, 64), vars, expr_sub_xor.get(),
            MaskedOptions(64, msb)
        );
        ASSERT_TRUE(res_sub_xor.has_value());
        ASSERT_EQ(res_sub_xor->kind, SimplifyOutcome::Kind::kSimplified);
        EXPECT_FALSE(ContainsType(*res_sub_xor->expr, Expr::Kind::kShr));
        for (int i = 0; i < 256; ++i) {
            const auto in = RandomInputs(rng, 2, 64);
            EXPECT_EQ(
                EvalOutcome(*res_sub_xor, vars, in, 64) & msb,
                Eval(*expr_sub_xor, in, 64) & msb
            );
        }
    }

    // 3) Case A — low-bit demanded (`Bitmask(W - 1)`): both `+D` and `-D` collapse cleanly.
    {
        const uint64_t low = Bitmask(63);
        auto d_sub = make_d_sub();
        auto r_sub = Simplify(
            EvaluateBooleanSignature(*d_sub, 2, 64), vars, d_sub.get(), MaskedOptions(64, low)
        );
        ASSERT_TRUE(r_sub.has_value());
        ASSERT_EQ(r_sub->kind, SimplifyOutcome::Kind::kSimplified);
        EXPECT_FALSE(ContainsType(*r_sub->expr, Expr::Kind::kShr));

        auto neg_d_sub = Expr::Negate(make_d_sub());
        auto r_neg_sub = Simplify(
            EvaluateBooleanSignature(*neg_d_sub, 2, 64), vars, neg_d_sub.get(),
            MaskedOptions(64, low)
        );
        ASSERT_TRUE(r_neg_sub.has_value());
        ASSERT_EQ(r_neg_sub->kind, SimplifyOutcome::Kind::kSimplified);
        EXPECT_FALSE(ContainsType(*r_neg_sub->expr, Expr::Kind::kShr));

        auto d_add = make_d_add();
        auto r_add = Simplify(
            EvaluateBooleanSignature(*d_add, 2, 64), vars, d_add.get(), MaskedOptions(64, low)
        );
        ASSERT_TRUE(r_add.has_value());
        ASSERT_EQ(r_add->kind, SimplifyOutcome::Kind::kSimplified);
        EXPECT_FALSE(ContainsType(*r_add->expr, Expr::Kind::kShr));

        std::mt19937_64 rng(420);
        for (int i = 0; i < 256; ++i) {
            const auto in = RandomInputs(rng, 2, 64);
            EXPECT_EQ(EvalOutcome(*r_sub, vars, in, 64) & low, (~in[0] & in[1]) & low);
            EXPECT_EQ(EvalOutcome(*r_neg_sub, vars, in, 64) & low, (0ULL - (~in[0] & in[1])) & low);
            EXPECT_EQ(EvalOutcome(*r_add, vars, in, 64) & low, (in[0] & in[1]) & low);
        }
    }

    // 4) Soundness negative tests: `-D` and `D + c` under MSB-only demand MUST NOT drop `low_part`.
    {
        // Exhaustive check at W=4 on `-D_sub = ((a - b) >>u 1) - ((a ^ b) >>u 1)`.
        const uint64_t msb4 = uint64_t{ 1 } << 3;
        auto neg_d = Expr::Add(
            Expr::LogicalShr(Expr::Add(Var(0), Expr::Negate(Var(1))), 1),
            Expr::Negate(Expr::LogicalShr(Expr::BitwiseXor(Var(0), Var(1)), 1))
        );
        if (auto rw = RewriteShiftIdentities(*neg_d, msb4, 4)) {
            for (uint64_t a = 0; a < 16; ++a) {
                for (uint64_t b = 0; b < 16; ++b) {
                    EXPECT_EQ(Eval(*rw, { a, b }, 4) & msb4, Eval(*neg_d, { a, b }, 4) & msb4)
                        << "a=" << a << " b=" << b;
                }
            }
        }
        // Exhaustive check at W=4 on `D_sub + c` under MSB-only demand.
        auto d_plus_c = Expr::Add(make_d_sub(), Var(2));
        if (auto rw = RewriteShiftIdentities(*d_plus_c, msb4, 4)) {
            for (uint64_t a = 0; a < 16; ++a) {
                for (uint64_t b = 0; b < 16; ++b) {
                    for (uint64_t c : { uint64_t{ 0 }, uint64_t{ 1 }, uint64_t{ 7 },
                                        uint64_t{ 8 }, uint64_t{ 15 } }) {
                        EXPECT_EQ(
                            Eval(*rw, { a, b, c }, 4) & msb4,
                            Eval(*d_plus_c, { a, b, c }, 4) & msb4
                        );
                    }
                }
            }
        }
    }

    // 5) Canonicalized constant subtraction `a + (-C)` paired with `a ^ C`, plus `a + C`.
    {
        const std::vector< std::string > v1 = { "a" };
        const uint64_t C   = 0x123456789ABCDEF0ULL;
        const uint64_t msb = uint64_t{ 1 } << 63;

        auto expr_sub_c = Expr::BitwiseOr(
            Expr::Add(
                Expr::LogicalShr(Expr::BitwiseXor(Var(0), Const(C)), 1),
                Expr::Negate(Expr::LogicalShr(Expr::Add(Var(0), Const(0ULL - C)), 1))
            ),
            Expr::Add(Var(0), Const(0ULL - C))
        );
        auto res_sub_c = Simplify(
            EvaluateBooleanSignature(*expr_sub_c, 1, 64), v1, expr_sub_c.get(),
            MaskedOptions(64, msb)
        );
        ASSERT_TRUE(res_sub_c.has_value());
        ASSERT_EQ(res_sub_c->kind, SimplifyOutcome::Kind::kSimplified);
        EXPECT_FALSE(ContainsType(*res_sub_c->expr, Expr::Kind::kShr));

        auto expr_add_c = Expr::BitwiseAnd(
            Expr::Add(
                Expr::LogicalShr(Expr::Add(Var(0), Const(C)), 1),
                Expr::Negate(Expr::LogicalShr(Expr::BitwiseXor(Var(0), Const(C)), 1))
            ),
            Expr::Add(Var(0), Const(C))
        );
        auto res_add_c = Simplify(
            EvaluateBooleanSignature(*expr_add_c, 1, 64), v1, expr_add_c.get(),
            MaskedOptions(64, msb)
        );
        ASSERT_TRUE(res_add_c.has_value());
        ASSERT_EQ(res_add_c->kind, SimplifyOutcome::Kind::kSimplified);
        EXPECT_FALSE(ContainsType(*res_add_c->expr, Expr::Kind::kShr));

        std::mt19937_64 rng(430);
        for (int i = 0; i < 256; ++i) {
            const auto in = RandomInputs(rng, 1, 64);
            EXPECT_EQ(
                EvalOutcome(*res_sub_c, v1, in, 64) & msb,
                ((in[0] - C) & msb)
            );
            EXPECT_EQ(EvalOutcome(*res_add_c, v1, in, 64) & msb, 0ULL);
        }
    }

    // 6) Case C — full-width exact replacement: `D_sub | (a - b)` loses both shifts and
    //    agrees at all 64 bits.
    {
        auto expr = Expr::BitwiseOr(make_d_sub(), Expr::Add(Var(0), Expr::Negate(Var(1))));
        auto sig  = EvaluateBooleanSignature(*expr, 2, 64);
        Options full_opts;
        full_opts.bitwidth = 64;
        auto res = Simplify(sig, vars, expr.get(), full_opts);
        ASSERT_TRUE(res.has_value());
        ASSERT_EQ(res->kind, SimplifyOutcome::Kind::kSimplified);
        EXPECT_FALSE(ContainsType(*res->expr, Expr::Kind::kShr))
            << Render(*res->expr, res->real_vars);
        std::mt19937_64 rng(440);
        for (int i = 0; i < 256; ++i) {
            const auto in = RandomInputs(rng, 2, 64);
            EXPECT_EQ(EvalOutcome(*res, vars, in, 64), Eval(*expr, in, 64));
        }
    }
}

TEST(ShiftLiftingTest, Chunk2AndChunk3CorpusCoreGaps) {
    // 1) Chunk-2 #1 (`C1311DD4DBBDD645`): masked OR distribution + slice merge + known-zero mask drop.
    //    `((((v0 & 0xFFFFFFFF) << 25) | (v1 & 0x1FFFFFF)) & 0xFFF80000) | ((v1 & 0x1FFFFFF) & 0x7FFFF)`
    //    under `demanded = 0xC0000000FFFFFFFF` -> `((v0 & 0xFFFFFFFF) << 25) | (v1 & 0x1FFFFFF)`.
    {
        const std::vector< std::string > vars = { "v0", "v1" };
        const uint64_t dem                    = 0xC0000000FFFFFFFFULL;
        auto make_a = []() {
            return Expr::Mul(
                Expr::BitwiseAnd(Var(0), Const(0xFFFFFFFFULL)), Const(uint64_t{ 1 } << 25)
            );
        };
        auto make_b = []() { return Expr::BitwiseAnd(Var(1), Const(0x1FFFFFFULL)); };
        auto expr = Expr::BitwiseOr(
            Expr::BitwiseAnd(Expr::BitwiseOr(make_a(), make_b()), Const(0xFFF80000ULL)),
            Expr::BitwiseAnd(make_b(), Const(0x7FFFFULL))
        );
        auto sig = EvaluateBooleanSignature(*expr, 2, 64);
        auto res = Simplify(sig, vars, expr.get(), MaskedOptions(64, dem));
        ASSERT_TRUE(res.has_value());
        ASSERT_EQ(res->kind, SimplifyOutcome::Kind::kSimplified);
        EXPECT_TRUE(IsBetter(ComputeCost(*res->expr).cost, ComputeCost(*expr).cost))
            << Render(*res->expr, res->real_vars);
        std::mt19937_64 rng(501);
        for (int i = 0; i < 256; ++i) {
            const auto in = RandomInputs(rng, 2, 64);
            EXPECT_EQ(EvalOutcome(*res, vars, in, 64) & dem, Eval(*expr, in, 64) & dem);
        }
        // Negative: at full 64-bit width, bits 32..56 of `v0 << 25` ARE masked out by `0xFFF80000`,
        // so any full-width simplification must still agree on all 64 bits.
        Options full_opts;
        full_opts.bitwidth = 64;
        auto res_full      = Simplify(sig, vars, expr.get(), full_opts);
        ASSERT_TRUE(res_full.has_value());
        if (res_full->kind == SimplifyOutcome::Kind::kSimplified) {
            for (int i = 0; i < 256; ++i) {
                const auto in = RandomInputs(rng, 2, 64);
                EXPECT_EQ(EvalOutcome(*res_full, vars, in, 64), Eval(*expr, in, 64));
            }
        }
    }

    // 2) Chunk-2 #2 (`7EEC26EB634B7A51`): kAdd trailing-zero demand + generalized adjacent-shift XOR.
    //    `(((x & ~0xF) - 32) >>u 5) ^ (x >>u 4)` under `demanded = 1` -> `(x - 16) >>u 5`.
    {
        const std::vector< std::string > vars = { "x" };
        auto expr = Expr::BitwiseXor(
            Expr::LogicalShr(
                Expr::Add(
                    Expr::BitwiseAnd(Var(0), Const(0xFFFFFFFFFFFFFFF0ULL)),
                    Const(0ULL - 32ULL)
                ),
                5
            ),
            Expr::LogicalShr(Var(0), 4)
        );
        auto sig = EvaluateBooleanSignature(*expr, 1, 64);
        auto res = Simplify(sig, vars, expr.get(), MaskedOptions(64, 1));
        ASSERT_TRUE(res.has_value());
        ASSERT_EQ(res->kind, SimplifyOutcome::Kind::kSimplified);
        EXPECT_FALSE(ContainsType(*res->expr, Expr::Kind::kXor))
            << Render(*res->expr, res->real_vars);
        EXPECT_FALSE(ContainsType(*res->expr, Expr::Kind::kAnd))
            << Render(*res->expr, res->real_vars);
        std::mt19937_64 rng(502);
        for (int i = 0; i < 256; ++i) {
            const auto in = RandomInputs(rng, 1, 64);
            EXPECT_EQ(EvalOutcome(*res, vars, in, 64) & 1, Eval(*expr, in, 64) & 1);
            EXPECT_EQ(EvalOutcome(*res, vars, in, 64) & 1, ((in[0] - 16ULL) >> 5) & 1);
        }
        // Opposite bit_{b+k} (`-delta`): `((x - 16) >>u 5) ^ (x >>u 4)` == `(x - 32) >>u 5` at bit 0.
        auto expr_opp = Expr::BitwiseXor(
            Expr::LogicalShr(Expr::Add(Var(0), Const(0ULL - 16ULL)), 5),
            Expr::LogicalShr(Var(0), 4)
        );
        auto res_opp = Simplify(
            EvaluateBooleanSignature(*expr_opp, 1, 64), vars, expr_opp.get(), MaskedOptions(64, 1)
        );
        ASSERT_TRUE(res_opp.has_value());
        ASSERT_EQ(res_opp->kind, SimplifyOutcome::Kind::kSimplified);
        EXPECT_FALSE(ContainsType(*res_opp->expr, Expr::Kind::kXor));
        for (int i = 0; i < 256; ++i) {
            const auto in = RandomInputs(rng, 1, 64);
            EXPECT_EQ(EvalOutcome(*res_opp, vars, in, 64) & 1, Eval(*expr_opp, in, 64) & 1);
        }
        // Negative: mismatched low `b + k` bits (`C1 = -15, C2 = 0`) must NOT mis-simplify.
        auto expr_bad = Expr::BitwiseXor(
            Expr::LogicalShr(Expr::Add(Var(0), Const(0ULL - 15ULL)), 5),
            Expr::LogicalShr(Var(0), 4)
        );
        auto res_bad = Simplify(
            EvaluateBooleanSignature(*expr_bad, 1, 64), vars, expr_bad.get(), MaskedOptions(64, 1)
        );
        ASSERT_TRUE(res_bad.has_value());
        if (res_bad->kind == SimplifyOutcome::Kind::kSimplified) {
            for (int i = 0; i < 256; ++i) {
                const auto in = RandomInputs(rng, 1, 64);
                EXPECT_EQ(EvalOutcome(*res_bad, vars, in, 64) & 1, Eval(*expr_bad, in, 64) & 1);
            }
        }
    }

    // 3) Chunk-2 #3 (`FE145C9C81BED354`): power-of-two `Lift()` distributing into `kXor` + narrowing polish.
    //    `((x >>u 1) ^ 0x3FFBFFFF) - ((x + 0x80001) >>u 1)` (i32, `demanded = 0x3EE47FFC`) -> 1 op (`~x`).
    {
        const std::vector< std::string > vars = { "x" };
        const uint64_t dem                    = 0x3EE47FFCULL;
        auto expr = Expr::Add(
            Expr::BitwiseXor(Expr::LogicalShr(Var(0), 1), Const(0x3FFBFFFFULL)),
            Expr::Negate(Expr::LogicalShr(Expr::Add(Var(0), Const(0x80001ULL)), 1))
        );
        auto sig = EvaluateBooleanSignature(*expr, 1, 32);
        auto res = Simplify(sig, vars, expr.get(), MaskedOptions(32, dem));
        ASSERT_TRUE(res.has_value());
        ASSERT_EQ(res->kind, SimplifyOutcome::Kind::kSimplified);
        EXPECT_FALSE(ContainsType(*res->expr, Expr::Kind::kShr))
            << Render(*res->expr, res->real_vars);
        EXPECT_LE(ComputeCost(*res->expr).cost.weighted_size, 4U)
            << Render(*res->expr, res->real_vars);
        std::mt19937_64 rng(503);
        for (int i = 0; i < 256; ++i) {
            const auto in = RandomInputs(rng, 1, 32);
            EXPECT_EQ(EvalOutcome(*res, vars, in, 32) & dem, Eval(*expr, in, 32) & dem);
            EXPECT_EQ(EvalOutcome(*res, vars, in, 32) & dem, (~in[0]) & dem);
        }
    }

    // 4) Chunk-3 Gap #5 (`2890434E521FFC4B`): `Lift()` distributing into `kOr`.
    //    `((((x & 0xFFFF) >>u 1) | 0x7FFFFFFC) - ((-8 - (x & 0xFFFF)) >>u 1)) * 2 & 8` -> `(x + 4) & 8`.
    {
        const std::vector< std::string > vars = { "x" };
        auto x16 = []() { return Expr::BitwiseAnd(Var(0), Const(0xFFFFULL)); };
        auto sub = Expr::Add(
            Expr::BitwiseOr(Expr::LogicalShr(x16(), 1), Const(0x7FFFFFFCULL)),
            Expr::Negate(Expr::LogicalShr(
                Expr::Add(Const(0xFFFFFFF8ULL), Expr::Negate(x16())), 1
            ))
        );
        auto expr = Expr::BitwiseAnd(Expr::Mul(std::move(sub), Const(2)), Const(8));
        auto sig  = EvaluateBooleanSignature(*expr, 1, 32);
        Options full_opts;
        full_opts.bitwidth = 32;
        auto res = Simplify(sig, vars, expr.get(), full_opts);
        ASSERT_TRUE(res.has_value());
        ASSERT_EQ(res->kind, SimplifyOutcome::Kind::kSimplified);
        EXPECT_FALSE(ContainsType(*res->expr, Expr::Kind::kShr))
            << Render(*res->expr, res->real_vars);
        std::mt19937_64 rng(504);
        for (int i = 0; i < 256; ++i) {
            const auto in = RandomInputs(rng, 1, 32);
            EXPECT_EQ(EvalOutcome(*res, vars, in, 32), Eval(*expr, in, 32));
            EXPECT_EQ(EvalOutcome(*res, vars, in, 32), ((in[0] & 0xFFFFULL) + 4ULL) & 8ULL);
        }
    }

    // 5) Chunk-3 Gap #4 (`F8A5C5C53F19A747`): ceiling-division indicator `((-(x & 7)) >> 3 & 1) + (x >> 3)`.
    {
        const std::vector< std::string > vars = { "x" };
        const uint64_t dem                    = 0x0FFFFFFFULL;
        auto expr = Expr::Add(
            Expr::BitwiseAnd(
                Expr::LogicalShr(Expr::Negate(Expr::BitwiseAnd(Var(0), Const(7))), 3), Const(1)
            ),
            Expr::LogicalShr(Var(0), 3)
        );
        auto sig = EvaluateBooleanSignature(*expr, 1, 32);
        auto res = Simplify(sig, vars, expr.get(), MaskedOptions(32, dem));
        ASSERT_TRUE(res.has_value());
        ASSERT_EQ(res->kind, SimplifyOutcome::Kind::kSimplified);
        EXPECT_LE(ComputeCost(*res->expr).cost.weighted_size, 4U)
            << Render(*res->expr, res->real_vars);
        std::mt19937_64 rng(505);
        for (int i = 0; i < 256; ++i) {
            const auto in = RandomInputs(rng, 1, 32);
            EXPECT_EQ(EvalOutcome(*res, vars, in, 32) & dem, Eval(*expr, in, 32) & dem);
            EXPECT_EQ(
                EvalOutcome(*res, vars, in, 32) & dem, (((in[0] + 7ULL) & 0xFFFFFFFFULL) >> 3) & dem
            );
        }
    }

    // 6) Chunk-3 Gap #2 (`353B3FF17CBCB8A6`): left-shifted operand peeling `X * 2` narrows `X` to `Bitmask(63)`.
    {
        const std::vector< std::string > vars = { "a", "b", "c" };
        auto b_lo = []() { return Expr::BitwiseAnd(Var(1), Const(0xFFFFFFFFULL)); };
        auto axorb = [&]() { return Expr::BitwiseXor(Var(0), b_lo()); };
        auto part1 = Expr::LogicalShr(Expr::Add(axorb(), Var(0)), 1);
        auto part2 = Expr::Add(
            Expr::BitwiseAnd(axorb(), b_lo()), Expr::LogicalShr(b_lo(), 1)
        );
        auto diff = Expr::Add(std::move(part1), Expr::Negate(std::move(part2)));
        auto expr = Expr::Mul(Expr::BitwiseOr(std::move(diff), Var(2)), Const(2));
        auto sig  = EvaluateBooleanSignature(*expr, 3, 64);
        Options full_opts;
        full_opts.bitwidth = 64;
        auto res = Simplify(sig, vars, expr.get(), full_opts);
        ASSERT_TRUE(res.has_value());
        ASSERT_EQ(res->kind, SimplifyOutcome::Kind::kSimplified);
        EXPECT_FALSE(ContainsType(*res->expr, Expr::Kind::kShr))
            << Render(*res->expr, res->real_vars);
        std::mt19937_64 rng(506);
        for (int i = 0; i < 256; ++i) {
            const auto in = RandomInputs(rng, 3, 64);
            EXPECT_EQ(EvalOutcome(*res, vars, in, 64), Eval(*expr, in, 64));
        }
    }

    // 7) Chunk-3 Gaps #6 & #7 (`BB480A650B828588` / `4E841D2C07A04C78`):
    //    `~(X | Y) - (X & Y)` where `X, Y` contain `sext`/`ashr` + shared sum `A` -> cancels `A`.
    {
        const std::vector< std::string > vars = { "v0", "v1", "v2" };
        auto make_sext32 = [](uint32_t idx) {
            return Expr::Add(
                Expr::BitwiseXor(
                    Expr::BitwiseAnd(Var(idx), Const(0xFFFFFFFFULL)), Const(0x80000000ULL)
                ),
                Const(0xFFFFFFFF80000000ULL)
            );
        };
        auto make_a = [&]() {
            return Expr::Add(make_sext32(0), Const(0ULL - 28158492787343632ULL));
        };
        auto make_x = [&]() {
            return Expr::Add(Const(0ULL - 2ULL), Expr::Negate(Expr::Add(make_a(), Var(1))));
        };
        auto make_y = [&]() { return Expr::Add(make_a(), make_sext32(2)); };
        auto inner  = Expr::Add(
            Expr::BitwiseNot(Expr::BitwiseOr(make_x(), make_y())),
            Expr::Negate(Expr::BitwiseAnd(make_x(), make_y()))
        );
        auto outer = Expr::BitwiseNot(CloneExpr(*inner));

        Options full_opts;
        full_opts.bitwidth = 64;
        for (const Expr *target : { inner.get(), outer.get() }) {
            auto sig = EvaluateBooleanSignature(*target, 3, 64);
            auto res = Simplify(sig, vars, target, full_opts);
            ASSERT_TRUE(res.has_value());
            ASSERT_EQ(res->kind, SimplifyOutcome::Kind::kSimplified);
            EXPECT_TRUE(IsBetter(ComputeCost(*res->expr).cost, ComputeCost(*target).cost))
                << Render(*res->expr, res->real_vars);
            // `v0` (`A`) must cancel completely!
            EXPECT_EQ(std::find(res->real_vars.begin(), res->real_vars.end(), "v0"),
                      res->real_vars.end())
                << Render(*res->expr, res->real_vars);
            std::mt19937_64 rng(507);
            for (int i = 0; i < 256; ++i) {
                const auto in = RandomInputs(rng, 3, 64);
                EXPECT_EQ(EvalOutcome(*res, vars, in, 64), Eval(*target, in, 64));
            }
        }
    }
}

TEST(ShiftLiftingTest, Chunk4CorpusCoreGaps) {
    // 1) Chunk-4 #1 (`0x140A56390`, `23782B921AB8CC30`): complementary shift sum
    //    `((x - 3) >>u 4) + ((2 - x) >>u 4) - ((2 - x) >>u 3)`
    //    - under `demanded = 0x0FFFFFFF` -> `(x - 3) >>u 3`
    //    - full-width i32 -> `((x - 3) >>u 3) - 0x10000000`
    //    Plus direct `(y >>u k) + (~y >>u k) == Bitmask(W - k)` at W=32, 64.
    {
        const std::vector< std::string > vars = { "x" };
        auto y     = []() { return Expr::Add(Var(0), Const(0xFFFFFFFDULL)); }; // x - 3
        auto not_y = []() { return Expr::Add(Const(2), Expr::Negate(Var(0))); }; // 2 - x == ~y
        auto expr  = Expr::Add(
            Expr::Add(Expr::LogicalShr(y(), 4), Expr::Negate(Expr::LogicalShr(not_y(), 3))),
            Expr::LogicalShr(not_y(), 4)
        );
        const uint64_t dem = 0x0FFFFFFFULL;
        auto sig           = EvaluateBooleanSignature(*expr, 1, 32);

        auto res_dem = Simplify(sig, vars, expr.get(), MaskedOptions(32, dem));
        ASSERT_TRUE(res_dem.has_value());
        ASSERT_EQ(res_dem->kind, SimplifyOutcome::Kind::kSimplified);
        EXPECT_LE(ComputeCost(*res_dem->expr).cost.weighted_size, 4U)
            << Render(*res_dem->expr, res_dem->real_vars);
        std::mt19937_64 rng(601);
        for (int i = 0; i < 256; ++i) {
            const auto in = RandomInputs(rng, 1, 32);
            EXPECT_EQ(EvalOutcome(*res_dem, vars, in, 32) & dem, Eval(*expr, in, 32) & dem);
            EXPECT_EQ(
                EvalOutcome(*res_dem, vars, in, 32) & dem,
                (((in[0] - 3ULL) & 0xFFFFFFFFULL) >> 3) & dem
            );
        }

        Options full_opts;
        full_opts.bitwidth = 32;
        auto res_full      = Simplify(sig, vars, expr.get(), full_opts);
        ASSERT_TRUE(res_full.has_value());
        ASSERT_EQ(res_full->kind, SimplifyOutcome::Kind::kSimplified);
        EXPECT_LE(ComputeCost(*res_full->expr).cost.weighted_size, 6U)
            << Render(*res_full->expr, res_full->real_vars);
        for (int i = 0; i < 256; ++i) {
            const auto in = RandomInputs(rng, 1, 32);
            EXPECT_EQ(EvalOutcome(*res_full, vars, in, 32), Eval(*expr, in, 32));
        }

        // Direct `(x >>u 5) + (~x >>u 5) == Bitmask(59)` at 64-bit.
        auto comp_sum = Expr::Add(
            Expr::LogicalShr(Var(0), 5), Expr::LogicalShr(Expr::BitwiseNot(Var(0)), 5)
        );
        Options opts64;
        opts64.bitwidth = 64;
        auto res64      = Simplify(
            EvaluateBooleanSignature(*comp_sum, 1, 64), vars, comp_sum.get(), opts64
        );
        ASSERT_TRUE(res64.has_value());
        ASSERT_EQ(res64->kind, SimplifyOutcome::Kind::kSimplified);
        ASSERT_EQ(res64->expr->kind, Expr::Kind::kConstant);
        EXPECT_EQ(res64->expr->constant_val, Bitmask(59));
    }

    // 2) Chunk-4 #2 (`0x141369EE0`, `7E455BABD4B9F636`): exact 13-inst reproducer
    //    `((((455 - (sp & -16)) >> 1 ^ C1) + ((C4 - (sp & -16)) >> 1) +
    //      (((455 - (sp & -16)) & M7) ^ -2)) & -32 ^ C11) >> 54 & 255`
    //    simplifies cleanly to `(((sp & -16) - 456) >> 54) & 255` (zero inner shifts).
    {
        const std::vector< std::string > vars = { "sp" };
        auto s = []() { return Expr::BitwiseAnd(Var(0), Const(0xFFFFFFFFFFFFFFF0ULL)); };
        auto u = [&]() { return Expr::Add(Const(455ULL), Expr::Negate(s())); };
        auto t1 = Expr::BitwiseXor(Expr::LogicalShr(u(), 1), Const(0xFF7FFFFFFF7FFFCCULL));
        auto t2 = Expr::LogicalShr(
            Expr::Add(Const(0xFEFFFFFFFF000160ULL), Expr::Negate(s())), 1
        );
        auto t3 = Expr::BitwiseXor(
            Expr::BitwiseAnd(u(), Const(0xFEFFFFFFFEFFFF90ULL)), Const(0xFFFFFFFFFFFFFFFEULL)
        );
        auto sum = Expr::Add(Expr::Add(std::move(t1), std::move(t2)), std::move(t3));
        auto x11 = Expr::BitwiseXor(
            Expr::BitwiseAnd(std::move(sum), Const(0xFFFFFFFFFFFFFFE0ULL)),
            Const(0x0100000035E55440ULL)
        );
        auto expr = Expr::BitwiseAnd(Expr::LogicalShr(std::move(x11), 54), Const(255ULL));

        Options opts64;
        opts64.bitwidth             = 64;
        opts64.read_shifted_operand = true;
        auto sig                    = EvaluateBooleanSignature(*expr, 1, 64);
        auto res                    = Simplify(sig, vars, expr.get(), opts64);
        ASSERT_TRUE(res.has_value());
        ASSERT_EQ(res->kind, SimplifyOutcome::Kind::kSimplified);
        EXPECT_LE(ComputeCost(*res->expr).cost.weighted_size, 10U)
            << Render(*res->expr, res->real_vars);
        std::mt19937_64 rng(602);
        for (int i = 0; i < 256; ++i) {
            const auto in = RandomInputs(rng, 1, 64);
            EXPECT_EQ(EvalOutcome(*res, vars, in, 64), Eval(*expr, in, 64));
            const uint64_t expected = (((in[0] & 0xFFFFFFFFFFFFFFF0ULL) - 455ULL) >> 54) & 255ULL;
            EXPECT_EQ(EvalOutcome(*res, vars, in, 64), expected);
        }
    }

    // 2b) Soundness negative tests for monotone carry-barrier & trailing-zero pruning in kAdd:
    //     - `(x & ~8) + 8` under `demanded = 0x10`: bit 3 of `l_nz` is 0, `r_nz = 8` -> `carry_into`
    //       has bit 4 = 0, BUT `r_nz` has bit 3 = 1, wait: `8` cannot carry into bit 4 when bit 3 of
    //       `x` is 0 (`0 + 8 = 8`, no carry into bit 4!).
    //     - `(x & ~8) + 9` under `demanded = 0x10`: bit 3 of `l_nz` is 0, `l_nz = ~8`, `r_nz = 9`:
    //       `0x7 + 0x9 = 0x10` -> CAN carry into bit 4! Must NOT drop `+ 9`!
    //     - `(x & ~0xF) + 0x16` under `demanded = 0x10`: must NOT drop `& ~0xF` from `x`!
    {
        const std::vector< std::string > vars = { "x" };
        auto expr_carry = Expr::Add(Expr::BitwiseAnd(Var(0), Const(~uint64_t{ 8 })), Const(9));
        auto res_carry  = Simplify(
            EvaluateBooleanSignature(*expr_carry, 1, 64), vars, expr_carry.get(),
            MaskedOptions(64, 0x10ULL)
        );
        ASSERT_TRUE(res_carry.has_value());
        std::mt19937_64 rng(603);
        if (res_carry->kind == SimplifyOutcome::Kind::kSimplified) {
            for (int i = 0; i < 256; ++i) {
                const auto in = RandomInputs(rng, 1, 64);
                EXPECT_EQ(
                    EvalOutcome(*res_carry, vars, in, 64) & 0x10ULL,
                    Eval(*expr_carry, in, 64) & 0x10ULL
                );
            }
        }

        auto expr_align =
            Expr::Add(Expr::BitwiseAnd(Var(0), Const(~uint64_t{ 0xF })), Const(0x16));
        auto res_align = Simplify(
            EvaluateBooleanSignature(*expr_align, 1, 64), vars, expr_align.get(),
            MaskedOptions(64, 0x10ULL)
        );
        ASSERT_TRUE(res_align.has_value());
        if (res_align->kind == SimplifyOutcome::Kind::kSimplified) {
            for (int i = 0; i < 256; ++i) {
                const auto in = RandomInputs(rng, 1, 64);
                EXPECT_EQ(
                    EvalOutcome(*res_align, vars, in, 64) & 0x10ULL,
                    Eval(*expr_align, in, 64) & 0x10ULL
                );
            }
        }
    }

    // 3) Chunk-4 #3 (`0x141042ED0`, `205A2D84CDA05DD9`): repeated-subexpression inner
    //    simplification fallback eliminates dead variable `sp` (`v0`) completely from
    //    `((%9 & 0xFFFFFFFC) + (%9 >>u 32)) << 8`.
    {
        const std::vector< std::string > vars = { "sp", "y" };
        auto make_inner = []() {
            auto s     = []() { return Expr::BitwiseAnd(Var(0), Const(0xFFFFFFFFFFFFFFF0ULL)); };
            auto y_or  = []() { return Expr::BitwiseOr(Var(1), Const(0xFFFFFFFF0000003FULL)); };
            auto x_add = [&]() { return Expr::Add(s(), Const(912337532ULL)); };
            auto not_x = [&]() {
                return Expr::Add(Const(0ULL - 912337533ULL), Expr::Negate(s()));
            };
            auto p6 = Expr::Mul(
                Expr::Add(Expr::BitwiseXor(x_add(), y_or()), not_x()), Const(4ULL)
            );
            auto p8 = Expr::Mul(Expr::BitwiseAnd(not_x(), y_or()), Const(8ULL));
            return Expr::Add(std::move(p6), Expr::Negate(std::move(p8)));
        };
        auto expr = Expr::Mul(
            Expr::Add(
                Expr::BitwiseAnd(make_inner(), Const(4294967292ULL)),
                Expr::LogicalShr(make_inner(), 32)
            ),
            Const(256ULL)
        );

        Options opts64;
        opts64.bitwidth = 64;
        auto sig        = EvaluateBooleanSignature(*expr, 2, 64);
        auto res        = Simplify(sig, vars, expr.get(), opts64);
        ASSERT_TRUE(res.has_value());
        ASSERT_EQ(res->kind, SimplifyOutcome::Kind::kSimplified);
        EXPECT_TRUE(IsBetter(ComputeCost(*res->expr).cost, ComputeCost(*expr).cost))
            << Render(*res->expr, res->real_vars);
        // `sp` must be completely eliminated!
        EXPECT_EQ(
            std::find(res->real_vars.begin(), res->real_vars.end(), "sp"), res->real_vars.end()
        ) << Render(*res->expr, res->real_vars);
        std::mt19937_64 rng(604);
        for (int i = 0; i < 256; ++i) {
            const auto in = RandomInputs(rng, 2, 64);
            EXPECT_EQ(EvalOutcome(*res, vars, in, 64), Eval(*expr, in, 64));
        }
    }
}
