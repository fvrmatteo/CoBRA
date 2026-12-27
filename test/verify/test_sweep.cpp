#include "cobra/verify/Sweep.h"

#include <bitwuzla/cpp/bitwuzla.h>
#include <gtest/gtest.h>

#include <atomic>
#include <chrono>

using namespace cobra;
using bitwuzla::Kind;
using bitwuzla::Term;

namespace {

    bitwuzla::Result Solve(bitwuzla::TermManager &terms, const std::vector< Term > &assertions, uint64_t ms) {
        bitwuzla::Options options;
        options.set(bitwuzla::Option::TIME_LIMIT_PER, ms);
        bitwuzla::Bitwuzla solver(terms, options);
        for (const auto &assertion : assertions) {
            solver.assert_formula(assertion);
        }
        return solver.check_sat();
    }

    SweepSettings Budget(std::chrono::milliseconds ms) {
        return SweepSettings{ .deadline = std::chrono::steady_clock::now() + ms };
    }

    // An obfuscated `b & ~a`, written with a borrow:
    // ((a ^ b) >> 1) - (((a - b) >> 1) | (b > a) << 63).
    Term HiddenAndNot(bitwuzla::TermManager &t, const Term &a, const Term &b) {
        const auto sort = a.sort();
        const Term one  = t.mk_bv_one(sort);
        const Term top  = t.mk_bv_min_signed(sort);
        const Term zero = t.mk_bv_zero(sort);
        const Term half = t.mk_term(Kind::BV_SHR, { t.mk_term(Kind::BV_XOR, { a, b }), one });
        const Term diff = t.mk_term(
            Kind::BV_OR,
            { t.mk_term(Kind::BV_SHR, { t.mk_term(Kind::BV_SUB, { a, b }), one }),
              t.mk_term(Kind::ITE, { t.mk_term(Kind::BV_UGT, { b, a }), top, zero }) }
        );
        return t.mk_term(Kind::BV_SUB, { half, diff });
    }

    // (x ^ b) + x with x = b & ~a is b again: one layer of the obfuscator's
    // identity update.
    Term Layer(bitwuzla::TermManager &t, const Term &a, const Term &b) {
        const Term hidden = HiddenAndNot(t, a, b);
        return t.mk_term(Kind::BV_ADD, { t.mk_term(Kind::BV_XOR, { hidden, b }), hidden });
    }

} // namespace

// Two layers of the identity feed a comparison that is then compared with
// itself through the plain value: UNSAT, and Bitwuzla alone needs seconds.
TEST(Sweep, ProvesStackedCarryIdentity) {
    bitwuzla::TermManager t;
    const auto sort = t.mk_bv_sort(64);
    const Term v0   = t.mk_const(sort, "v0");
    const Term v1   = t.mk_const(sort, "v1");
    const Term v2   = t.mk_const(sort, "v2");
    const Term v3   = t.mk_const(sort, "v3");
    const Term key  = t.mk_bv_value_uint64(sort, 0xFCD082FB84A92363ull);
    const Term b    = t.mk_term(Kind::BV_XOR, { v2, key });
    const Term once = Layer(t, t.mk_term(Kind::BV_NOT, { v1 }), b);
    const Term twice = Layer(t, t.mk_term(Kind::BV_NOT, { v0 }), once);
    const Term limit = t.mk_term(Kind::BV_NOT, { v3 });
    const Term question = t.mk_term(
        Kind::DISTINCT,
        { t.mk_term(Kind::BV_UGT, { twice, limit }), t.mk_term(Kind::BV_ULT, { limit, b }) }
    );

    SweepCounters counters;
    const auto swept = SweepFormula(t, { question }, Budget(std::chrono::milliseconds(5000)), &counters);
    ASSERT_EQ(swept.size(), 1u);
    EXPECT_GT(counters.proved, 0u);
    EXPECT_GT(counters.synthesized, 0u);
    EXPECT_EQ(Solve(t, swept, 1000), bitwuzla::Result::UNSAT);
}

// What the sweep hands back must be satisfiable when the question is.
TEST(Sweep, KeepsSatisfiableQuestionsSatisfiable) {
    bitwuzla::TermManager t;
    const auto sort = t.mk_bv_sort(32);
    const Term x    = t.mk_const(sort, "x");
    const Term y    = t.mk_const(sort, "y");
    // x * 3 + (y & 0) == 7 has a solution; (y & 0) agrees with zero everywhere.
    const Term sum = t.mk_term(
        Kind::BV_ADD,
        { t.mk_term(Kind::BV_MUL, { x, t.mk_bv_value_uint64(sort, 3) }),
          t.mk_term(Kind::BV_AND, { y, t.mk_bv_zero(sort) }) }
    );
    const Term question = t.mk_term(Kind::EQUAL, { sum, t.mk_bv_value_uint64(sort, 7) });
    const auto swept    = SweepFormula(t, { question }, Budget(std::chrono::milliseconds(2000)));
    EXPECT_EQ(Solve(t, swept, 1000), bitwuzla::Result::SAT);
}

// A comparison against one particular value is false on every random input,
// so it is offered `false` - and the solver must turn that down.
TEST(Sweep, RefutesCandidatesTheSamplesMisled) {
    bitwuzla::TermManager t;
    const auto sort    = t.mk_bv_sort(64);
    const Term x       = t.mk_const(sort, "x");
    const Term rare    = t.mk_term(Kind::EQUAL, { x, t.mk_bv_value_uint64(sort, 0x123456789ABCDEF1ull) });
    SweepCounters counters;
    const auto swept = SweepFormula(t, { rare }, Budget(std::chrono::milliseconds(2000)), &counters);
    EXPECT_GT(counters.refuted, 0u);
    EXPECT_EQ(Solve(t, swept, 1000), bitwuzla::Result::SAT);
}

// Once the other side of a race has answered, nothing more is asked.
TEST(Sweep, StopsWhenAsked) {
    bitwuzla::TermManager t;
    const auto sort = t.mk_bv_sort(64);
    const Term a    = t.mk_const(sort, "a");
    const Term b    = t.mk_const(sort, "b");
    const Term question =
        t.mk_term(Kind::DISTINCT, { Layer(t, t.mk_term(Kind::BV_NOT, { a }), b), b });
    const std::atomic< bool > stop{ true };
    SweepSettings settings = Budget(std::chrono::milliseconds(5000));
    settings.stop          = &stop;
    SweepCounters counters;
    const auto swept = SweepFormula(t, { question }, settings, &counters);
    EXPECT_EQ(counters.lemmas, 0u);
    ASSERT_EQ(swept.size(), 1u);
    EXPECT_EQ(swept.front().id(), question.id());
}

// A sum of partial products over an arithmetic value: `2 * (t & x) + (t ^ x)`
// is `t + x`, which the formula never spells out. With `t` two equal sums that
// differ in their constants' top bits, the question folds to an identity in `y`.
TEST(Sweep, SynthesizesLinearCombinationsOverAtoms) {
    bitwuzla::TermManager t;
    const auto sort = t.mk_bv_sort(64);
    const Term x    = t.mk_const(sort, "x");
    const Term y    = t.mk_const(sort, "y");
    const auto value = [&](uint64_t v) { return t.mk_bv_value_uint64(sort, v); };
    const auto sum = [&](uint64_t key, uint64_t offset) {
        const Term first = t.mk_term(Kind::BV_ADD, { t.mk_term(Kind::BV_NEG, { x }), value(1) });
        const Term second =
            t.mk_term(Kind::BV_XOR, { t.mk_term(Kind::BV_ADD, { y, value(0xFFFFFFFFDE6DC016ull) }), value(key) });
        const Term third = t.mk_term(
            Kind::BV_OR,
            { t.mk_term(Kind::BV_ADD, { t.mk_term(Kind::BV_MUL, { y, value(2) }), value(offset) }),
              value(0x43247FF4ull) }
        );
        return t.mk_term(Kind::BV_ADD, { t.mk_term(Kind::BV_ADD, { first, second }), third });
    };
    const Term low  = sum(0x7FFFFFFFDE6DC005ull, 0x7FFFFFFFBCDB802Cull);
    const Term high = sum(0xFFFFFFFFDE6DC005ull, 0xFFFFFFFFBCDB802Cull);
    const Term lhs  = t.mk_term(
        Kind::BV_ADD,
        { t.mk_term(Kind::BV_MUL, { t.mk_term(Kind::BV_AND, { low, x }), value(2) }),
          t.mk_term(Kind::BV_XOR, { high, x }) }
    );
    const Term question = t.mk_term(Kind::DISTINCT, { lhs, t.mk_term(Kind::BV_ADD, { y, value(16) }) });

    SweepCounters counters;
    const auto swept = SweepFormula(t, { question }, Budget(std::chrono::milliseconds(5000)), &counters);
    EXPECT_GT(counters.synthesized, 0u);
    EXPECT_EQ(Solve(t, swept, 2000), bitwuzla::Result::UNSAT);
}

// A linear candidate is proved over the atoms it was read over, free. The
// candidate spells `a & b` the way the tree does, so cutting every term the two
// sides share would cut that too, and `3 * c + (a ^ b) == a + b + c` is false
// for a free `c`: the identity would never be proved.
TEST(Sweep, ProvesLinearCandidatesOverTheirAtoms) {
    bitwuzla::TermManager t;
    const auto sort  = t.mk_bv_sort(64);
    const Term x     = t.mk_const(sort, "x");
    const Term y     = t.mk_const(sort, "y");
    const Term a     = t.mk_term(Kind::BV_MUL, { x, y });
    const Term b     = t.mk_term(Kind::BV_ADD, { x, y });
    const Term three = t.mk_bv_value_uint64(sort, 3);
    const Term tree  = t.mk_term(
        Kind::BV_ADD,
        { t.mk_term(Kind::BV_MUL, { three, t.mk_term(Kind::BV_AND, { a, b }) }),
          t.mk_term(Kind::BV_XOR, { a, b }) }
    );
    const Term question = t.mk_term(Kind::DISTINCT, { tree, t.mk_bv_value_uint64(sort, 12345) });

    SweepCounters counters;
    SweepFormula(t, { question }, Budget(std::chrono::milliseconds(5000)), &counters);
    EXPECT_GT(counters.synthesized, 0u);
    EXPECT_GT(counters.generalized, 0u);
}

// A displacement hidden behind the carry identity simulates to one value, a
// genuine function of its input to many, and an operator the sweep does not
// evaluate to nothing at all.
TEST(Sweep, SimulatesTermsWithTheSolversSemantics) {
    bitwuzla::TermManager t;
    const auto sort = t.mk_bv_sort(64);
    const Term sp   = t.mk_const(sort, "sp");
    const Term a    = t.mk_const(sort, "a");

    // sp + (a & ~sp) - (a & ~sp) - 0x40, with the `and not` written the
    // obfuscator's way on one side only: always -0x40 away from sp.
    const Term hidden = HiddenAndNot(t, sp, a);
    const Term plain  = t.mk_term(Kind::BV_AND, { a, t.mk_term(Kind::BV_NOT, { sp }) });
    const Term offset = t.mk_bv_value_uint64(sort, 0x40);
    const Term address = t.mk_term(
        Kind::BV_SUB, { t.mk_term(Kind::BV_ADD, { sp, t.mk_term(Kind::BV_SUB, { hidden, plain }) }), offset }
    );
    const auto displacement = SimulateTerm(t, t.mk_term(Kind::BV_SUB, { address, sp }));
    ASSERT_TRUE(displacement.has_value());
    for (const uint64_t value : *displacement) {
        EXPECT_EQ(value, uint64_t{ 0 } - 0x40);
    }

    const auto moving = SimulateTerm(t, t.mk_term(Kind::BV_SUB, { t.mk_term(Kind::BV_ADD, { sp, a }), sp }));
    ASSERT_TRUE(moving.has_value());
    EXPECT_NE(moving->front(), moving->back());

    // Division by zero is all ones, as the solver has it: the first input
    // puts every constant at zero.
    const auto quotient = SimulateTerm(t, t.mk_term(Kind::BV_UDIV, { a, sp }));
    ASSERT_TRUE(quotient.has_value());
    EXPECT_EQ(quotient->front(), ~uint64_t{ 0 });

    EXPECT_FALSE(SimulateTerm(t, t.mk_term(Kind::BV_SDIV, { a, sp })).has_value());
    const Term wide = t.mk_const(t.mk_bv_sort(128), "wide");
    EXPECT_FALSE(SimulateTerm(t, t.mk_term(Kind::BV_ADD, { wide, wide })).has_value());
}

// A model the solver found evaluates to the value the solver reports, and the
// same model with a constant no assertion mentions changed is a model too: its
// value is another the term can take, found without asking again.
TEST(Sweep, EvaluatesTermsAtAModelAndItsNeighbours) {
    bitwuzla::TermManager t;
    const auto sort = t.mk_bv_sort(64);
    const Term sp   = t.mk_const(sort, "sp");
    const Term x    = t.mk_const(sort, "x");
    const Term pick = t.mk_const(t.mk_bool_sort(), "pick");

    // pick ? x : x + 8, minus sp; the assertion constrains `pick` and `x` only.
    const Term eight   = t.mk_bv_value_uint64(sort, 8);
    const Term chosen  = t.mk_term(Kind::ITE, { pick, x, t.mk_term(Kind::BV_ADD, { x, eight }) });
    const Term value   = t.mk_term(Kind::BV_SUB, { chosen, sp });
    const Term guarded = t.mk_term(
        Kind::IMPLIES, { pick, t.mk_term(Kind::BV_ULT, { x, t.mk_bv_value_uint64(sort, 100) }) }
    );

    bitwuzla::Options options;
    options.set(bitwuzla::Option::PRODUCE_MODELS, true);
    bitwuzla::Bitwuzla solver(t, options);
    solver.assert_formula(guarded);
    ASSERT_EQ(solver.check_sat(), bitwuzla::Result::SAT);
    const auto number = [&](const Term &term) {
        const Term v = solver.get_value(term);
        return v.sort().is_bool() ? uint64_t{ v.is_true() } : std::stoull(v.value< std::string >(2), nullptr, 2);
    };
    const uint64_t expected = number(value);

    std::unordered_map< uint64_t, uint64_t > model{
        { sp.id(), number(sp) }, { x.id(), number(x) }, { pick.id(), number(pick) }
    };
    auto moved       = model;
    moved[sp.id()] += 0x100;
    const auto values = EvaluateTerm(t, value, { model, moved });
    ASSERT_TRUE(values.has_value());
    EXPECT_EQ((*values)[0], expected);
    EXPECT_EQ((*values)[1], expected - 0x100);

    // An input that leaves a constant out is not an input.
    EXPECT_FALSE(EvaluateTerm(t, value, { { { sp.id(), 0 } } }).has_value());
}

// Nested depth-3 linear MBA using `bvshl(..., 1)` and `(concat (extract 62 0 x) #b0)`
// collapses bottom-up into pure bitwise XOR and proves UNSAT in milliseconds.
TEST(Sweep, ProvesNestedShiftAndConcatLinearMBA) {
    bitwuzla::TermManager t;
    const auto sort = t.mk_bv_sort(64);
    const Term v0   = t.mk_const(sort, "v0");
    const Term v2   = t.mk_const(sort, "v2");
    const Term v3   = t.mk_const(sort, "v3");
    const Term one  = t.mk_bv_one(sort);
    const Term zero = t.mk_bv_zero(sort);
    const Term all1 = t.mk_bv_value_uint64(sort, ~uint64_t{ 0 });
    const Term def0 = t.mk_term(
        Kind::BV_SUB,
        { t.mk_term(Kind::BV_XOR, { v3, v2 }),
          t.mk_term(Kind::BV_SHL, { t.mk_term(Kind::BV_AND, { t.mk_term(Kind::BV_XOR, { v3, all1 }), v2 }), one }) }
    );
    const Term def1   = t.mk_term(Kind::BV_OR, { def0, v0 });
    const Term def2   = t.mk_term(Kind::BV_SUB, { zero, t.mk_term(Kind::BV_AND, { def0, v0 }) });
    const Term sum12  = t.mk_term(Kind::BV_ADD, { def1, def2 });
    const Term low63  = t.mk_term(Kind::BV_EXTRACT, { t.mk_term(Kind::BV_AND, { sum12, v0 }) }, { 62, 0 });
    const Term twice  = t.mk_term(Kind::BV_CONCAT, { low63, t.mk_bv_zero(t.mk_bv_sort(1)) });
    const Term lhs    = t.mk_term(
        Kind::BV_ADD,
        { t.mk_term(Kind::BV_ADD, { t.mk_term(Kind::BV_ADD, { v0, def1 }), def2 }),
          t.mk_term(Kind::BV_NEG, { twice }) }
    );
    const Term question = t.mk_term(Kind::DISTINCT, { lhs, t.mk_term(Kind::BV_SUB, { v3, v2 }) });

    SweepCounters counters;
    const auto swept = SweepFormula(t, { question }, Budget(std::chrono::milliseconds(500)), &counters);
    ASSERT_EQ(swept.size(), 1u);
    EXPECT_GT(counters.proved, 0u);
    EXPECT_EQ(Solve(t, swept, 500), bitwuzla::Result::UNSAT);
}

// Split borrow-shift identity across an arithmetic sum cancels `bvlshr(_, 1)` and
// `ite(bvult, 2^63, 0)` cleanly via Theorem 1.
TEST(Sweep, ProvesSplitBorrowShiftIdentity) {
    bitwuzla::TermManager t;
    const auto sort = t.mk_bv_sort(64);
    const Term v0   = t.mk_const(sort, "v0");
    const Term v1   = t.mk_const(sort, "v1");
    const Term v2   = t.mk_const(sort, "v2");
    const Term one  = t.mk_bv_one(sort);
    const Term zero = t.mk_bv_zero(sort);
    const Term all1 = t.mk_bv_value_uint64(sort, ~uint64_t{ 0 });
    const Term top  = t.mk_bv_min_signed(sort);
    const Term def0 = t.mk_term(Kind::BV_AND, { t.mk_term(Kind::BV_XOR, { v2, all1 }), v1 });
    const Term def1 = t.mk_term(Kind::BV_AND, { v2, t.mk_term(Kind::BV_XOR, { v1, all1 }) });
    const Term def2 = t.mk_term(Kind::BV_SUB, { zero, def1 });
    const Term def3 = t.mk_term(Kind::BV_ADD, { t.mk_term(Kind::BV_ADD, { def0, all1 }), def2 });
    const Term def4 = t.mk_term(Kind::BV_XOR, { t.mk_term(Kind::BV_ADD, { def1, t.mk_term(Kind::BV_SUB, { zero, def0 }) }), v0 });
    const Term s1   = t.mk_term(Kind::BV_SUB, { zero, t.mk_term(Kind::BV_AND, { def3, v0 }) });
    const Term s2   = t.mk_term(Kind::BV_SHR, { t.mk_term(Kind::BV_XOR, { v0, all1 }), one });
    const Term diff = t.mk_term(
        Kind::BV_ADD,
        { t.mk_term(Kind::BV_ADD, { t.mk_term(Kind::BV_ADD, { def2, all1 }), def0 }),
          t.mk_term(Kind::BV_SUB, { zero, def4 }) }
    );
    const Term s3   = t.mk_term(Kind::BV_SUB, { zero, t.mk_term(Kind::BV_SHR, { diff, one }) });
    const Term b1   = t.mk_bv_one(t.mk_bv_sort(1));
    const Term b0   = t.mk_bv_zero(t.mk_bv_sort(1));
    const Term cond = t.mk_term(
        Kind::EQUAL, { t.mk_term(Kind::ITE, { t.mk_term(Kind::BV_ULT, { def3, def4 }), b1, b0 }), b1 }
    );
    const Term s4  = t.mk_term(Kind::ITE, { cond, top, zero });
    const Term lhs = t.mk_term(Kind::BV_ADD, { t.mk_term(Kind::BV_ADD, { t.mk_term(Kind::BV_ADD, { s1, s2 }), s3 }), s4 });
    const Term rhs = t.mk_term(Kind::BV_ADD, { t.mk_term(Kind::BV_ADD, { t.mk_term(Kind::BV_SUB, { zero, v1 }), t.mk_term(Kind::BV_SUB, { zero, v0 }) }), v2 });
    const Term question = t.mk_term(Kind::DISTINCT, { lhs, rhs });

    SweepCounters counters;
    const auto swept = SweepFormula(t, { question }, Budget(std::chrono::milliseconds(1000)), &counters);
    ASSERT_EQ(swept.size(), 1u);
    EXPECT_GT(counters.proved, 0u);
    EXPECT_EQ(Solve(t, swept, 500), bitwuzla::Result::UNSAT);
}

// Affine-atom basis alignment collapses `((v2 + x) - 2*(v2 & (x + c))) + c` to `v2 ^ (x + c)`,
// canceling `(x + c)` against an outer XOR.
TEST(Sweep, AlignsAffineAtomsForLinearMBA) {
    bitwuzla::TermManager t;
    const auto sort = t.mk_bv_sort(32);
    const Term v2   = t.mk_const(sort, "v2");
    const Term v3   = t.mk_const(sort, "v3");
    const Term v4   = t.mk_const(sort, "v4");
    const Term c    = t.mk_bv_value_uint64(sort, 0x388);
    const Term one  = t.mk_bv_one(sort);
    const Term def0 = t.mk_term(Kind::BV_ADD, { v3, c });
    const Term inner = t.mk_term(
        Kind::BV_ADD,
        { t.mk_term(
              Kind::BV_SUB,
              { t.mk_term(Kind::BV_ADD, { v2, v3 }),
                t.mk_term(Kind::BV_SHL, { t.mk_term(Kind::BV_AND, { v2, def0 }), one }) }
          ),
          c }
    );
    const Term lhs      = t.mk_term(Kind::BV_XOR, { inner, t.mk_term(Kind::BV_XOR, { def0, v4 }) });
    const Term question = t.mk_term(Kind::DISTINCT, { lhs, t.mk_term(Kind::BV_XOR, { v2, v4 }) });

    SweepCounters counters;
    const auto swept = SweepFormula(t, { question }, Budget(std::chrono::milliseconds(500)), &counters);
    ASSERT_EQ(swept.size(), 1u);
    EXPECT_GT(counters.proved, 0u);
    EXPECT_EQ(Solve(t, swept, 500), bitwuzla::Result::UNSAT);
}

// Repeated-subterm constant cut proves `(~@def3 + v3) & (@def3 - v3) == 0` in <1ms even
// when `@def3` is an obfuscated borrow-shift tree.
TEST(Sweep, CutsRepeatedSubtermsAgainstConstants) {
    bitwuzla::TermManager t;
    const auto sort64 = t.mk_bv_sort(64);
    const auto sort32 = t.mk_bv_sort(32);
    const Term v0     = t.mk_const(sort64, "v0");
    const Term v1     = t.mk_const(sort32, "v1");
    const Term v2     = t.mk_const(sort32, "v2");
    const Term v3     = t.mk_const(sort64, "v3");
    const Term one    = t.mk_bv_one(sort64);
    const Term z1     = t.mk_term(Kind::BV_ZERO_EXTEND, { v1 }, { 32 });
    const Term z2     = t.mk_term(Kind::BV_ZERO_EXTEND, { v2 }, { 32 });
    const Term def0   = t.mk_term(Kind::BV_NOT, { z2 });
    const Term def1   = t.mk_term(Kind::BV_SHR, { t.mk_term(Kind::BV_XOR, { z1, def0 }), one });
    const Term def2   = t.mk_term(Kind::BV_SHR, { t.mk_term(Kind::BV_SUB, { def0, z1 }), one });
    const Term def3   = t.mk_term(Kind::BV_SUB, { def1, def2 });
    const Term def4   = t.mk_term(Kind::BV_NOT, { def3 });
    const Term def5   = t.mk_term(
        Kind::BV_AND, { t.mk_term(Kind::BV_ADD, { def4, v3 }), t.mk_term(Kind::BV_SUB, { def3, v3 }) }
    );
    const Term lhs = t.mk_term(
        Kind::BV_ULT, { t.mk_term(Kind::BV_ADD, { t.mk_term(Kind::BV_ADD, { v0, def5 }), def4 }),
                        t.mk_term(Kind::BV_ADD, { def5, def4 }) }
    );
    const Term rhs      = t.mk_term(Kind::BV_UGT, { v0, def3 });
    const Term question = t.mk_term(Kind::DISTINCT, { lhs, rhs });

    SweepCounters counters;
    const auto swept = SweepFormula(t, { question }, Budget(std::chrono::milliseconds(500)), &counters);
    ASSERT_EQ(swept.size(), 1u);
    EXPECT_GT(counters.proved, 0u);
    EXPECT_EQ(Solve(t, swept, 500), bitwuzla::Result::UNSAT);
}
