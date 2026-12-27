#include "cobra/core/BitWidth.h"
#include "cobra/core/Expr.h"
#include "cobra/core/RingProof.h"
#include "cobra/core/SignatureChecker.h"

#include <gtest/gtest.h>

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <memory>
#include <random>
#include <vector>

using namespace cobra;

namespace {

    using E = std::unique_ptr< Expr >;

    E V(uint32_t i) { return Expr::Variable(i); }
    E C(uint64_t c) { return Expr::Constant(c); }
    E Add(E a, E b) { return Expr::Add(std::move(a), std::move(b)); }
    E Sub(E a, E b) { return Expr::Add(std::move(a), Expr::Negate(std::move(b))); }
    E Mul(E a, E b) { return Expr::Mul(std::move(a), std::move(b)); }
    E Xor(E a, E b) { return Expr::BitwiseXor(std::move(a), std::move(b)); }
    E And(E a, E b) { return Expr::BitwiseAnd(std::move(a), std::move(b)); }
    E Or(E a, E b) { return Expr::BitwiseOr(std::move(a), std::move(b)); }
    E Not(E a) { return Expr::BitwiseNot(std::move(a)); }
    E Neg(E a) { return Expr::Negate(std::move(a)); }
    E Shr(E a, uint64_t k) { return Expr::LogicalShr(std::move(a), k); }
    E Slt(E a, E b) { return Expr::CmpSlt(std::move(a), std::move(b)); }
    E Ult(E a, E b) { return Expr::CmpUlt(std::move(a), std::move(b)); }
    E Eq(E a, E b) { return Expr::CmpEq(std::move(a), std::move(b)); }

    // `c ? a : b` the way the detector spells a select: `b ^ ((a ^ b) & -c)`.
    E Select(E c, E a, E b) {
        E b2 = CloneExpr(*b);
        return Xor(std::move(b), And(Xor(std::move(a), std::move(b2)), Neg(std::move(c))));
    }

    // Exhaustive over two variables at 8 bits.
    bool EqualEverywhere(const Expr &a, const Expr &b) {
        std::vector< uint64_t > values(2);
        for (uint64_t x = 0; x < 256; ++x) {
            for (uint64_t y = 0; y < 256; ++y) {
                values[0] = x;
                values[1] = y;
                if (EvalExpr(a, values, 8) != EvalExpr(b, values, 8)) {
                    return false;
                }
            }
        }
        return true;
    }

    constexpr uint64_t kOffset = 0xcbf29ce484222325ULL;
    constexpr uint64_t kPrime  = 0x100000001b3ULL;

} // namespace

TEST(RingProof, XorWithAComplementedConstantTimesAnOddConstant) {
    // ((v0 ^ ~K) + 1) * P == (-P) * (K ^ v0)
    E lhs = Mul(Add(Xor(V(0), C(~kOffset)), C(1)), C(kPrime));
    E rhs = Mul(C(0 - kPrime), Xor(C(kOffset), V(0)));
    EXPECT_TRUE(ProveEqualByRingNormalForm(*lhs, *rhs, 64));
}

TEST(RingProof, ProductBehindASignConditionalNegation) {
    // c = v0 <s 0; d = c ? -v1 : v1; e = d * P
    // (c ? (d * -P) ^ e : 0) ^ e == v1 * P
    const auto c = [] { return Slt(V(0), C(0)); };
    const auto d = [&] { return Select(c(), Neg(V(1)), V(1)); };
    const auto e = [&] { return Mul(d(), C(kPrime)); };
    E lhs = Xor(Select(c(), Xor(Mul(d(), C(0 - kPrime)), e()), C(0)), e());
    E rhs = Mul(V(1), C(kPrime));
    EXPECT_TRUE(ProveEqualByRingNormalForm(*lhs, *rhs, 64));
}

TEST(RingProof, DoesNotProveWhatOnlyLooksAlike) {
    // A product is not its sum, a xor is not an add, and a comparison's value
    // matters where the two sides use it differently.
    EXPECT_FALSE(ProveEqualByRingNormalForm(*Mul(V(0), C(2)), *Xor(V(0), V(0)), 64));
    EXPECT_FALSE(ProveEqualByRingNormalForm(*Xor(V(0), C(5)), *Add(V(0), C(5)), 64));
    EXPECT_FALSE(ProveEqualByRingNormalForm(*And(V(0), V(1)), *Or(V(0), V(1)), 64));
    EXPECT_FALSE(ProveEqualByRingNormalForm(*Mul(Slt(V(0), C(0)), V(1)), *C(0), 64));
    EXPECT_FALSE(
        ProveEqualByRingNormalForm(*Select(Eq(V(0), C(7)), V(1), C(3)), *C(3), 64)
    );
    // Shifts are not divisions in the ring.
    EXPECT_FALSE(ProveEqualByRingNormalForm(*Shr(Mul(V(0), C(2)), 1), *V(0), 64));
    // The top-bit flip `a ^ c == ~(a ^ ~c)` must not lose the constant.
    EXPECT_FALSE(ProveEqualByRingNormalForm(*Xor(V(0), C(~kOffset)), *Not(Xor(V(0), C(~kOffset))), 64));
}

TEST(RingProof, ProvesTheIdentitiesItIsMeantTo) {
    EXPECT_TRUE(ProveEqualByRingNormalForm(*Add(Not(V(0)), C(1)), *Neg(V(0)), 64));
    EXPECT_TRUE(ProveEqualByRingNormalForm(*Xor(Xor(V(0), V(1)), V(1)), *V(0), 64));
    EXPECT_TRUE(ProveEqualByRingNormalForm(*Xor(Not(V(0)), Not(V(1))), *Xor(V(1), V(0)), 64));
    EXPECT_TRUE(ProveEqualByRingNormalForm(*Mul(Neg(V(0)), Neg(V(1))), *Mul(V(1), V(0)), 64));
    EXPECT_TRUE(ProveEqualByRingNormalForm(*And(V(0), C(~uint64_t{ 0 })), *V(0), 64));
    EXPECT_TRUE(ProveEqualByRingNormalForm(*Or(And(V(0), V(1)), And(V(1), V(0))), *And(V(0), V(1)), 64));
    EXPECT_TRUE(ProveEqualByRingNormalForm(*Select(Ult(V(0), V(1)), V(1), V(1)), *V(1), 64));
}

namespace {

    // A random expression over two variables, comparisons and selects included.
    E Random(std::mt19937_64 &rng, int depth) {
        const auto pick = [&](uint32_t n) { return static_cast< uint32_t >(rng() % n); };
        if (depth == 0 || pick(4) == 0) {
            switch (pick(3)) {
                case 0:
                    return V(0);
                case 1:
                    return V(1);
                default: {
                    static const uint64_t kConstants[] = { 0, 1, 2, 3, 0x7f, 0x80, 0xff, 0x55, 0xaa,
                                                           0xfe };
                    return C(kConstants[pick(10)]);
                }
            }
        }
        switch (pick(13)) {
            case 0:
                return Add(Random(rng, depth - 1), Random(rng, depth - 1));
            case 1:
                return Mul(Random(rng, depth - 1), Random(rng, depth - 1));
            case 2:
                return And(Random(rng, depth - 1), Random(rng, depth - 1));
            case 3:
                return Or(Random(rng, depth - 1), Random(rng, depth - 1));
            case 4:
                return Xor(Random(rng, depth - 1), Random(rng, depth - 1));
            case 5:
                return Not(Random(rng, depth - 1));
            case 6:
                return Neg(Random(rng, depth - 1));
            case 7:
                return Shr(Random(rng, depth - 1), pick(9));
            case 8:
                return Slt(Random(rng, depth - 1), Random(rng, depth - 1));
            case 9:
                return Ult(Random(rng, depth - 1), Random(rng, depth - 1));
            case 10:
                return Eq(Random(rng, depth - 1), Random(rng, depth - 1));
            case 11:
                return Select(Slt(V(pick(2)), C(0)), Random(rng, depth - 1), Random(rng, depth - 1));
            default:
                return Sub(Random(rng, depth - 1), Random(rng, depth - 1));
        }
    }

    // `expr` rewritten by identities that hold, so that the two are equal and
    // the prover has something true to find. Each rule is applied at random.
    E Rewrite(std::mt19937_64 &rng, const Expr &expr) {
        const auto child = [&](size_t i) { return Rewrite(rng, *expr.children[i]); };
        const bool fire  = rng() % 2 == 0;
        switch (expr.kind) {
            case Expr::Kind::kAdd:
                return fire ? Add(child(1), child(0)) : Add(child(0), child(1));
            case Expr::Kind::kMul:
                return fire ? Mul(Neg(child(1)), Neg(child(0))) : Mul(child(0), child(1));
            case Expr::Kind::kXor:
                return fire ? Xor(Not(child(1)), Not(child(0))) : Xor(child(0), child(1));
            case Expr::Kind::kAnd:
                return fire ? And(child(1), child(0)) : And(child(0), child(1));
            case Expr::Kind::kOr:
                return fire ? Or(child(1), child(0)) : Or(child(0), child(1));
            case Expr::Kind::kNot:
                return fire ? Sub(C(0xff), child(0)) : Not(child(0));
            case Expr::Kind::kNeg:
                return fire ? Add(Not(child(0)), C(1)) : Neg(child(0));
            case Expr::Kind::kShr:
                return Shr(child(0), expr.constant_val);
            case Expr::Kind::kCmpSlt:
                return Slt(child(0), child(1));
            case Expr::Kind::kCmpUlt:
                return Ult(child(0), child(1));
            case Expr::Kind::kCmpEq:
                return fire ? Eq(child(1), child(0)) : Eq(child(0), child(1));
            default:
                return CloneExpr(expr);
        }
    }

    // `expr` with one leaf nudged: usually a different function, and the
    // kind of near miss a careless normal form would call equal.
    E Mutate(std::mt19937_64 &rng, const Expr &expr) {
        E copy = CloneExpr(expr);
        std::vector< Expr * > leaves;
        std::vector< Expr * > stack{ copy.get() };
        while (!stack.empty()) {
            Expr *node = stack.back();
            stack.pop_back();
            if (node->children.empty()) {
                leaves.push_back(node);
            }
            for (auto &c : node->children) {
                stack.push_back(c.get());
            }
        }
        Expr *leaf = leaves[rng() % leaves.size()];
        if (leaf->kind == Expr::Kind::kConstant) {
            leaf->constant_val = (leaf->constant_val + 1 + rng() % 3) & 0xff;
        } else {
            leaf->var_index ^= 1;
        }
        return copy;
    }

} // namespace

// The property that matters: whatever the prover proves is true. Checked
// exhaustively at 8 bits on random pairs - unrelated, rewritten by true
// identities, and nudged into near misses.
TEST(RingProof, NeverProvesAFalseEquality) {
    // `RING_PROOF_FUZZ_ROUNDS=n` runs n times as many pairs, for a longer soak.
    const char *rounds_text = std::getenv("RING_PROOF_FUZZ_ROUNDS");
    const int rounds        = rounds_text != nullptr ? std::max(1, std::atoi(rounds_text)) : 1;
    std::mt19937_64 rng(20261003);
    int proved_rewrites = 0;
    int checked         = 0;
    for (int i = 0; i < 6000 * rounds; ++i) {
        E a = Random(rng, 4 + (i / 6000) % 2);
        E b;
        switch (i % 3) {
            case 0:
                b = Random(rng, 4);
                break;
            case 1:
                b = Rewrite(rng, *a);
                break;
            default:
                b = Mutate(rng, *Rewrite(rng, *a));
                break;
        }
        if (ProveEqualByRingNormalForm(*a, *b, 8)) {
            ++checked;
            ASSERT_TRUE(EqualEverywhere(*a, *b))
                << "proved but differs:\n  " << Render(*a, { "x", "y" }, 8) << "\n  "
                << Render(*b, { "x", "y" }, 8);
            proved_rewrites += i % 3 == 1 ? 1 : 0;
        }
    }
    // It must also be worth having: most true rewrites are proved.
    EXPECT_GT(proved_rewrites, 1500);
    EXPECT_GT(checked, 1500);
}

// A comparison is split on by what it compares, not by how it is written:
// `(x + y) == z` and `(y + x) == z` are one comparison, and `c * c == c` holds
// on both of its values. Split as two, the case where they differ is no case
// at all and the proof failed on it.
TEST(RingProof, SplitsAComparisonByItsNormalForm) {
    auto c1 = [] {
        return Expr::CmpEq(Expr::Add(Expr::Variable(0), Expr::Variable(1)), Expr::Variable(2));
    };
    auto c2 = [] {
        return Expr::CmpEq(Expr::Add(Expr::Variable(1), Expr::Variable(0)), Expr::Variable(2));
    };
    auto lhs = Expr::Mul(c1(), c1());
    auto rhs = c2();
    EXPECT_TRUE(ProveEqualByRingNormalForm(*lhs, *rhs, 64));
    EXPECT_TRUE(ProveEqualByRingNormalForm(*lhs, *rhs, 8));
}

// A comparison of constants is the constant it folds to, and splitting on it
// would only add cases that cannot happen.
TEST(RingProof, DoesNotSplitOnAFoldedComparison) {
    auto lhs = Expr::Add(
        Expr::Variable(0), Expr::CmpUlt(Expr::Constant(3), Expr::Constant(5))
    );
    auto rhs = Expr::Add(Expr::Variable(0), Expr::Constant(1));
    EXPECT_TRUE(ProveEqualByRingNormalForm(*lhs, *rhs, 32));
}

TEST(RingProof, ConstantMaskComplementsAndDisjointSums) {
    const uint64_t mask = 0x00000000D0210449ULL;
    // `(x & ~C) - ((x & C) ^ C) == x - C`
    auto lhs1 = Expr::Add(
        Expr::BitwiseAnd(Expr::Variable(0), Expr::Constant(~mask)),
        Expr::Negate(Expr::BitwiseXor(
            Expr::BitwiseAnd(Expr::Variable(0), Expr::Constant(mask)), Expr::Constant(mask)
        ))
    );
    auto rhs1 = Expr::Add(Expr::Variable(0), Expr::Constant(0ULL - mask));
    EXPECT_TRUE(ProveEqualByRingNormalForm(*lhs1, *rhs1, 64));

    // Disjoint multi-mask sums: `(x & 0x0F) + (x & 0xF0) == (x & 0xFF)`
    auto lhs2 = Expr::Add(
        Expr::BitwiseAnd(Expr::Variable(0), Expr::Constant(0x0FULL)),
        Expr::BitwiseAnd(Expr::Variable(0), Expr::Constant(0xF0ULL))
    );
    auto rhs2 = Expr::BitwiseAnd(Expr::Variable(0), Expr::Constant(0xFFULL));
    EXPECT_TRUE(ProveEqualByRingNormalForm(*lhs2, *rhs2, 64));

    // Overlapping masks must NOT falsely cancel: `(x & 0x0F) + (x & 0x1F) != (x & 0x1F)`
    auto bad = Expr::Add(
        Expr::BitwiseAnd(Expr::Variable(0), Expr::Constant(0x0FULL)),
        Expr::BitwiseAnd(Expr::Variable(0), Expr::Constant(0x1FULL))
    );
    EXPECT_FALSE(ProveEqualByRingNormalForm(*bad, *Expr::BitwiseAnd(Expr::Variable(0), Expr::Constant(0x1FULL)), 64));
}

TEST(RingProof, CombinedMBAMaskAndLowBitOr) {
    const uint64_t kC  = 0x00000000D0210449ULL;
    const uint64_t kK2 = 0x00000000000FFAB8ULL;
    auto mk_def0 = [&]() {
        return Expr::Add(
            Expr::BitwiseAnd(Expr::Variable(0), Expr::Constant(~kC)),
            Expr::Negate(Expr::BitwiseXor(
                Expr::BitwiseAnd(Expr::Variable(0), Expr::Constant(kC)), Expr::Constant(kC)
            ))
        );
    };
    auto mk_def1 = [&]() { return Expr::BitwiseXor(Expr::Variable(1), Expr::Constant(kC)); };
    auto mk_def2 = [&]() {
        auto inner = Expr::Add(
            Expr::Add(Expr::Variable(1), Expr::Constant(~kC + 1ULL)),
            Expr::BitwiseXor(
                Expr::BitwiseAnd(mk_def1(), Expr::Constant(~uint64_t{ 1 })),
                Expr::Constant(~uint64_t{ 1 })
            )
        );
        return Expr::Add(
            Expr::Add(
                Expr::Add(mk_def1(), Expr::Constant(1ULL)),
                Expr::BitwiseOr(std::move(inner), Expr::Constant(1ULL))
            ),
            Expr::Constant(kK2)
        );
    };
    auto lhs = Expr::Add(
        Expr::Mul(Expr::BitwiseAnd(mk_def0(), mk_def2()), Expr::Constant(2ULL)),
        Expr::BitwiseXor(mk_def0(), mk_def2())
    );
    const uint64_t kExpectedConst = (0ULL - kC) + (0ULL - kC) + kK2;
    auto rhs = Expr::Add(Expr::Add(Expr::Variable(0), Expr::Variable(1)), Expr::Constant(kExpectedConst));
    EXPECT_TRUE(ProveEqualByRingNormalForm(*lhs, *rhs, 64));
    auto bad_rhs = Expr::Add(Expr::Add(Expr::Variable(0), Expr::Variable(1)), Expr::Constant(kExpectedConst + 1ULL));
    EXPECT_FALSE(ProveEqualByRingNormalForm(*lhs, *bad_rhs, 64));
}

TEST(RingProof, NestedBitwiseMBAAndZeroCarryCollapse) {
    // Real-world `expression-dependence/86.smt2`:
    //   ((v0 ^ v1) ^ ((v0 + v2) - 2*(v0 & v2))) ^ v3 == (v1 ^ v2) ^ v3
    auto mba_xor = [](uint32_t a, uint32_t b) {
        return Expr::Add(
            Expr::Add(Expr::Variable(a), Expr::Variable(b)),
            Expr::Negate(Expr::Mul(Expr::BitwiseAnd(Expr::Variable(a), Expr::Variable(b)), Expr::Constant(2)))
        );
    };
    auto lhs = Expr::BitwiseXor(
        Expr::BitwiseXor(Expr::BitwiseXor(Expr::Variable(0), Expr::Variable(1)), mba_xor(0, 2)),
        Expr::Variable(3)
    );
    auto rhs = Expr::BitwiseXor(
        Expr::BitwiseXor(Expr::BitwiseXor(Expr::Variable(4), Expr::Variable(1)), mba_xor(4, 2)),
        Expr::Variable(3)
    );
    EXPECT_TRUE(ProveEqualByRingNormalForm(*lhs, *rhs, 64));
    EXPECT_TRUE(ProveEqualByRingNormalForm(*lhs, *rhs, 8));
}

TEST(RingProof, UAvgFloorAndSDiffHalfIdentities) {
    const uint64_t msb = uint64_t{ 1 } << 63;
    // `uavg_floor(a, b) - ((a ^ b) >> 1) == a & b` (exact for all 64-bit a, b; closes `258.smt2`)
    auto mk_uavg = [&](uint32_t a, uint32_t b) {
        auto sum = Expr::Add(Expr::Variable(a), Expr::Variable(b));
        auto carry = Expr::Mul(Expr::CmpUlt(CloneExpr(*sum), Expr::Variable(b)), Expr::Constant(msb));
        return Expr::BitwiseOr(Expr::LogicalShr(std::move(sum), 1), std::move(carry));
    };
    auto lhs_avg = Expr::Add(
        mk_uavg(0, 1),
        Expr::Negate(Expr::LogicalShr(Expr::BitwiseXor(Expr::Variable(0), Expr::Variable(1)), 1))
    );
    auto rhs_avg = Expr::BitwiseAnd(Expr::Variable(0), Expr::Variable(1));
    EXPECT_TRUE(ProveEqualByRingNormalForm(*lhs_avg, *rhs_avg, 64));

    // `sdiff_half(a, b) == (a & ~b) - ((a ^ b) >> 1) - ((a ^ b) & 1)` (closes `958.smt2`)
    auto diff = Expr::Add(Expr::Variable(0), Expr::Negate(Expr::Variable(1)));
    auto borrow = Expr::Mul(Expr::CmpUlt(Expr::Variable(0), Expr::Variable(1)), Expr::Constant(msb));
    auto lhs_diff = Expr::Add(Expr::LogicalShr(std::move(diff), 1), std::move(borrow));
    auto xab = Expr::BitwiseXor(Expr::Variable(0), Expr::Variable(1));
    auto rhs_diff = Expr::Add(
        Expr::Add(
            Expr::BitwiseAnd(Expr::Variable(0), Expr::BitwiseNot(Expr::Variable(1))),
            Expr::Negate(Expr::LogicalShr(CloneExpr(*xab), 1))
        ),
        Expr::Negate(Expr::BitwiseAnd(std::move(xab), Expr::Constant(1)))
    );
    EXPECT_TRUE(ProveEqualByRingNormalForm(*lhs_diff, *rhs_diff, 64));
}

TEST(RingProof, UnitOffsetHalvingAndEvenShiftExtraction) {
    const uint64_t msb = uint64_t{ 1 } << 63;
    // Real-world `778.smt2` core:
    //   (((x - 1) >> 1) | (msb ^ (msb & -(x == 0)))) + ((x >> 1) | msb) == x - 1
    auto x = []() { return Expr::Add(Expr::Variable(0), Expr::Negate(Expr::Variable(1))); };
    auto eq = Expr::CmpEq(Expr::Variable(0), Expr::Variable(1));
    auto hi = Expr::BitwiseXor(
        Expr::Constant(msb),
        Expr::BitwiseAnd(Expr::Constant(msb), Expr::Negate(std::move(eq)))
    );
    auto left = Expr::BitwiseOr(
        Expr::LogicalShr(Expr::Add(x(), Expr::Constant(~uint64_t{ 0 })), 1),
        std::move(hi)
    );
    auto right = Expr::BitwiseOr(Expr::LogicalShr(x(), 1), Expr::Constant(msb));
    auto lhs = Expr::Add(std::move(left), std::move(right));
    auto rhs = Expr::Add(x(), Expr::Constant(~uint64_t{ 0 }));
    EXPECT_TRUE(ProveEqualByRingNormalForm(*lhs, *rhs, 64));

    // Real-world `958.smt2` `@def4` core:
    //   (((~(u) - u) >> 1) | msb) == ~u   when `u = v & 0xFFFFFFFF`
    auto u = []() { return Expr::BitwiseAnd(Expr::Variable(0), Expr::Constant(0xFFFFFFFFULL)); };
    auto lhs2 = Expr::BitwiseOr(
        Expr::LogicalShr(Expr::Add(Expr::BitwiseNot(u()), Expr::Negate(u())), 1),
        Expr::Constant(msb)
    );
    auto rhs2 = Expr::BitwiseNot(u());
    EXPECT_TRUE(ProveEqualByRingNormalForm(*lhs2, *rhs2, 64));
}

TEST(RingProof, MsbAndComplementTermination) {
    // Regression test for infinite recursion between MSB shift-invariance and `(~a) & b`
    // complement canonicalization when a leading term has self-negating coefficient `2^(w-1)`
    // (e.g., `(0x80*x + 90) & 0x80` at 8 bits, or `((1<<63)*x + c) & (1<<63)` at 64 bits).
    auto lhs8 = Expr::BitwiseAnd(
        Expr::Add(Expr::Mul(Expr::Constant(0x80), Expr::Variable(0)), Expr::Constant(90)),
        Expr::Constant(0x80)
    );
    EXPECT_TRUE(ProveEqualByRingNormalForm(*lhs8, *lhs8, 8));

    auto lhs8_flip = Expr::BitwiseAnd(
        Expr::Add(Expr::Mul(Expr::Constant(0x80), Expr::Variable(0)), Expr::Constant(165)),
        Expr::Constant(0x80)
    );
    EXPECT_FALSE(ProveEqualByRingNormalForm(*lhs8, *lhs8_flip, 8));

    // Identity: `((~x) - msb) & msb == x & msb`.
    const uint64_t msb64 = uint64_t{ 1 } << 63;
    auto lhs64 = Expr::BitwiseAnd(
        Expr::Add(Expr::BitwiseNot(Expr::Variable(0)), Expr::Constant(msb64)),
        Expr::Constant(msb64)
    );
    auto rhs64 = Expr::BitwiseAnd(Expr::Variable(0), Expr::Constant(msb64));
    EXPECT_TRUE(ProveEqualByRingNormalForm(*lhs64, *rhs64, 64));

    // Negated variable masked by MSB must terminate cleanly.
    auto neg_msb = Expr::BitwiseAnd(Expr::Negate(Expr::Variable(0)), Expr::Constant(msb64));
    EXPECT_TRUE(ProveEqualByRingNormalForm(*neg_msb, *neg_msb, 64));
}

TEST(RingProof, ZeroOverflowHalvingAndKnownZeroMask) {
    const uint64_t mask32 = 0xFFFFFFFFULL;
    const uint64_t msb64  = uint64_t{ 1 } << 63;

    // Even-sum XOR halving with zero overflow (`cobra-slow-15`):
    //   a = (v0 & 0xFFFFFFFF) * 0x55555555, b = v0 & 0xFFFFFFFF
    //   (a & b) + ((a ^ b) >> 1) == (a + b) >> 1 == ((v0 & 0xFFFFFFFF) * 0x2AAAAAAB)
    auto vx = [&]() { return Expr::BitwiseAnd(Expr::Variable(0), Expr::Constant(mask32)); };
    auto va = [&]() { return Expr::Mul(vx(), Expr::Constant(0x55555555ULL)); };
    auto lhs = Expr::Add(
        Expr::BitwiseAnd(va(), vx()),
        Expr::LogicalShr(Expr::BitwiseXor(va(), vx()), 1)
    );
    auto rhs = Expr::Mul(vx(), Expr::Constant(0x2AAAAAABULL));
    EXPECT_TRUE(ProveEqualByRingNormalForm(*lhs, *rhs, 64));

    // Zero-overflow `uavg_ceil`:
    //   (a | b) - ((a ^ b) >> 1) == (a + b + ((a ^ b) & 1)) >> 1
    auto vb = [&]() { return Expr::BitwiseAnd(Expr::Variable(1), Expr::Constant(mask32)); };
    auto lhs_ceil = Expr::Add(
        Expr::BitwiseOr(vx(), vb()),
        Expr::Negate(Expr::LogicalShr(Expr::BitwiseXor(vx(), vb()), 1))
    );
    auto rhs_ceil = Expr::LogicalShr(
        Expr::Add(Expr::Add(vx(), vb()), Expr::BitwiseAnd(Expr::BitwiseXor(vx(), vb()), Expr::Constant(1))),
        1
    );
    EXPECT_TRUE(ProveEqualByRingNormalForm(*lhs_ceil, *rhs_ceil, 64));

    // Signed-negative check folds to 0 when KnownZeroMask proves MSB == 0 (`abs(x * 0x55555555)`):
    EXPECT_TRUE(ProveEqualByRingNormalForm(*Expr::CmpSlt(va(), Expr::Constant(0)), *Expr::Constant(0), 64));
    // Soundness guard: without the 32-bit mask, `v0 <s 0` is NOT 0.
    EXPECT_FALSE(ProveEqualByRingNormalForm(*Expr::CmpSlt(Expr::Variable(0), Expr::Constant(0)), *Expr::Constant(0), 64));

    // Bounded subtraction `KnownZeroMask`: `(0x7FFF... - (v0 & 0xFFFFFFFF)) & 0x7FFF... == 0x7FFF... - (v0 & 0xFFFFFFFF)`
    auto diff = Expr::Add(Expr::Constant(msb64 - 1), Expr::Negate(vx()));
    EXPECT_TRUE(ProveEqualByRingNormalForm(
        *Expr::BitwiseAnd(CloneExpr(*diff), Expr::Constant(msb64 - 1)), *diff, 64
    ));
    // Soundness guard: unbounded `v0` can underflow bit 63, so mask cannot be dropped.
    auto diff_unbounded = Expr::Add(Expr::Constant(msb64 - 1), Expr::Negate(Expr::Variable(0)));
    EXPECT_FALSE(ProveEqualByRingNormalForm(
        *Expr::BitwiseAnd(CloneExpr(*diff_unbounded), Expr::Constant(msb64 - 1)), *diff_unbounded, 64
    ));
}

TEST(RingProof, BitwiseAnfAndShiftMaskModuloReduction) {
    // 1. `0x140B4D790` `cobra-slow-1.ll`: `(v ^ K) & 0xFFFFFFFF == (v & 0xFFFFFFFF) ^ K`
    //    inside even-sum XOR halving with `((A ^ z) >> 1) ^ (K >> 1)`.
    const uint64_t K      = 1025389602ULL; // 0x3D1E3422 (even)
    const uint64_t mask32 = 0xFFFFFFFFULL;
    auto z = [&]() {
        return Expr::BitwiseAnd(
            Expr::BitwiseXor(Expr::LogicalShr(Expr::Variable(0), 9), Expr::LogicalShr(Expr::Variable(0), 4)),
            Expr::Constant(mask32)
        );
    };
    auto u = [&]() {
        return Expr::BitwiseAnd(
            Expr::BitwiseXor(
                Expr::BitwiseXor(Expr::LogicalShr(Expr::Variable(0), 9), Expr::LogicalShr(Expr::Variable(0), 4)),
                Expr::Constant(K)
            ),
            Expr::Constant(mask32)
        );
    };
    auto A     = [&]() { return Expr::Mul(u(), Expr::Constant(1431655765ULL)); };
    auto half1 = Expr::BitwiseXor(Expr::LogicalShr(Expr::BitwiseXor(A(), z()), 1), Expr::Constant(K >> 1));
    auto t12   = Expr::Add(Expr::Mul(u(), Expr::Constant(715827883ULL)), Expr::Negate(std::move(half1)));
    auto lhs1  = Expr::Add(Expr::BitwiseXor(CloneExpr(*t12), A()), std::move(t12));
    EXPECT_TRUE(ProveEqualByRingNormalForm(*lhs1, *A(), 64));

    // 2. `0x14080C910` `cand #10`: shift-mask split + factor-8 modulo reduction at 32 bits:
    //    `(((x * 0x55555555 + 0x70000000) >> 5) & 0x07FF0000) | (((x * 0x00AAAAA8) >> 8) & 0xFFFF)`
    //    `== (x * 0x55555555 + 0x70000000) >> 5`
    auto x28 = []() { return Expr::BitwiseAnd(Expr::Variable(0), Expr::Constant(268435455ULL)); };
    auto y_expr = [&]() {
        return Expr::LogicalShr(
            Expr::Add(Expr::Mul(x28(), Expr::Constant(1431655765ULL)), Expr::Constant(1879048192ULL)), 5
        );
    };
    auto hi_part = Expr::BitwiseAnd(y_expr(), Expr::Constant(134152192ULL));
    auto lo_part = Expr::BitwiseAnd(
        Expr::LogicalShr(Expr::Mul(x28(), Expr::Constant(11184808ULL)), 8), Expr::Constant(65535ULL)
    );
    auto lhs2 = Expr::BitwiseOr(std::move(lo_part), std::move(hi_part));
    EXPECT_TRUE(ProveEqualByRingNormalForm(*lhs2, *y_expr(), 32));

    // Soundness guard: wrong low constant (`11184816 != 11184808`) must NOT prove equal.
    auto bad_lo = Expr::BitwiseAnd(
        Expr::LogicalShr(Expr::Mul(x28(), Expr::Constant(11184816ULL)), 8), Expr::Constant(65535ULL)
    );
    auto bad_lhs2 = Expr::BitwiseOr(std::move(bad_lo), Expr::BitwiseAnd(y_expr(), Expr::Constant(134152192ULL)));
    EXPECT_FALSE(ProveEqualByRingNormalForm(*bad_lhs2, *y_expr(), 32));

    // 3. Per-bit masked 2-variable Boolean identity inside multiplication:
    //    `((a & M) | (b & M)) ^ ((a & M) & (b & M)) == (a ^ b) & M`
    const uint64_t M = 179648684ULL;
    auto a_m = [&]() { return Expr::BitwiseAnd(Expr::Variable(0), Expr::Constant(M)); };
    auto b_m = [&]() { return Expr::BitwiseAnd(Expr::Variable(1), Expr::Constant(M)); };
    auto lhs3 = Expr::Mul(
        Expr::Constant(2863311531ULL),
        Expr::BitwiseXor(Expr::BitwiseOr(a_m(), b_m()), Expr::BitwiseAnd(a_m(), b_m()))
    );
    auto rhs3 = Expr::Mul(
        Expr::Constant(2863311531ULL),
        Expr::BitwiseAnd(Expr::BitwiseXor(Expr::Variable(0), Expr::Variable(1)), Expr::Constant(M))
    );
    EXPECT_TRUE(ProveEqualByRingNormalForm(*lhs3, *rhs3, 32));

    // 4. `0x1407D92F0` `cand #2`: dead top-bit modulo under even scale `2 * (A & (~B ^ MSB))`:
    //    `((sp_a + K1) ^ (sp_a + v + K2)) - 2 * ((sp_a + K1) & (0x7FFF... - K2 - sp_a - v)) == v + (K2 - K1)`
    const uint64_t k1 = 5815773758ULL;
    const uint64_t k2 = 5815774038ULL;
    auto sp_a = []() { return Expr::BitwiseAnd(Expr::Variable(0), Expr::Constant(~uint64_t{ 15 })); };
    auto A4   = [&]() { return Expr::Add(sp_a(), Expr::Constant(k1)); };
    auto B4   = [&]() { return Expr::Add(Expr::Add(sp_a(), Expr::Variable(1)), Expr::Constant(k2)); };
    auto C4   = [&]() {
        return Expr::Add(
            Expr::Constant(0x7FFFFFFFFFFFFFFFULL - k2),
            Expr::Negate(Expr::Add(sp_a(), Expr::Variable(1)))
        );
    };
    auto lhs4 = Expr::Add(
        Expr::BitwiseXor(A4(), B4()),
        Expr::Negate(Expr::Mul(Expr::BitwiseAnd(A4(), C4()), Expr::Constant(2ULL)))
    );
    auto rhs4 = Expr::Add(Expr::Variable(1), Expr::Constant(k2 - k1));
    EXPECT_TRUE(ProveEqualByRingNormalForm(*lhs4, *rhs4, 64));
    EXPECT_FALSE(ProveEqualByRingNormalForm(*lhs4, *Expr::Add(Expr::Variable(1), Expr::Constant(k2 - k1 + 1)), 64));

    // 5. `0x14080C910` `cand #3`: Z/2^32 ring homomorphism under `& 0xFFFFFFFF`:
    //    `(((x * 0xAAAAAAAB) & 0xFFFFFFFF) + 0xAAAAAAAB) & ~0x100000000ULL == ((x + 1) * 0xAAAAAAAB) & 0xFFFFFFFF`
    const uint64_t kMul = 2863311531ULL;
    auto lhs5 = Expr::BitwiseAnd(
        Expr::Add(
            Expr::BitwiseAnd(Expr::Mul(Expr::Variable(0), Expr::Constant(kMul)), Expr::Constant(mask32)),
            Expr::Constant(kMul)
        ),
        Expr::Constant(~uint64_t{ 0x100000000ULL })
    );
    auto rhs5 = Expr::BitwiseAnd(
        Expr::Mul(Expr::Add(Expr::Variable(0), Expr::Constant(1ULL)), Expr::Constant(kMul)),
        Expr::Constant(mask32)
    );
    EXPECT_TRUE(ProveEqualByRingNormalForm(*lhs5, *rhs5, 64));

    // 6. `0x14080C910` `step=560` CAND #6 (exact 69-node expression):
    //    `(((bitwise_in(v0, v1) * 0xAAAAAAAB) & 0xFFFFFFFF) + 0xAAAAAAAB) & 0xFFFFFFFF`
    //    `== (0xAAAAAAAB * ((v0 & 0x7FFFFF) ^ (v1 & 0x0FFFFFFF) ^ 179648684) + 1789569707) & 0xFFFFFFFF`
    auto x0 = []() {
        return Expr::BitwiseAnd(
            Expr::BitwiseAnd(Expr::Variable(0), Expr::Constant(0xFFFFFFFFULL)),
            Expr::Constant(0xFFFFFFFF007FFFFFULL)
        );
    };
    auto x1 = []() {
        return Expr::BitwiseAnd(
            Expr::BitwiseAnd(Expr::Variable(1), Expr::Constant(0xFFFFFFFFULL)),
            Expr::Constant(0xFFFFFFFF0FFFFFFFULL)
        );
    };
    auto c6_t16 = Expr::BitwiseAnd(Expr::BitwiseAnd(x1(), Expr::Constant(3487916ULL)), x0());
    auto c6_t32 = Expr::BitwiseAnd(
        Expr::BitwiseXor(Expr::BitwiseAnd(x0(), Expr::Constant(4900691ULL)), Expr::Constant(88786771ULL)), x1()
    );
    auto c6_t45 = Expr::BitwiseAnd(Expr::BitwiseOr(x1(), x0()), Expr::Constant(179648684ULL));
    auto c6_t60 = Expr::BitwiseAnd(
        Expr::BitwiseXor(Expr::BitwiseAnd(x1(), Expr::Constant(4900691ULL)), Expr::Constant(4900691ULL)), x0()
    );
    auto c6_t64 = Expr::BitwiseOr(
        Expr::BitwiseXor(Expr::BitwiseOr(Expr::BitwiseOr(std::move(c6_t60), std::move(c6_t45)), std::move(c6_t32)),
                         Expr::Constant(1253390508ULL)),
        std::move(c6_t16)
    );
    auto c6_lhs = Expr::BitwiseAnd(
        Expr::Add(
            Expr::BitwiseAnd(Expr::Mul(std::move(c6_t64), Expr::Constant(2863311531ULL)), Expr::Constant(mask32)),
            Expr::Constant(2863311531ULL)
        ),
        Expr::Constant(mask32)
    );
    auto c6_rhs = Expr::BitwiseAnd(
        Expr::Add(
            Expr::Mul(
                Expr::Constant(2863311531ULL),
                Expr::BitwiseXor(
                    Expr::BitwiseXor(Expr::Constant(179648684ULL),
                                     Expr::BitwiseAnd(Expr::Variable(0), Expr::Constant(8388607ULL))),
                    Expr::BitwiseAnd(Expr::Variable(1), Expr::Constant(268435455ULL))
                )
            ),
            Expr::Constant(1789569707ULL)
        ),
        Expr::Constant(mask32)
    );
    EXPECT_TRUE(ProveEqualByRingNormalForm(*c6_lhs, *c6_rhs, 64));

    // 7. `0x14075EAA0` `expression-dependence` NO ANSWER #2 (nested `sdiff_half` via `kOr` inside `Sub`/`Xor`/`Add`):
    //    Let A = ~x, B = y, H = ((A - B) >> 1) | (2^63 * [A <u B]).
    //    Then T = ((~(x ^ y)) >> 1) - H == x & y, and (T ^ y) + T == y (independent of x!).
    auto nd2 = [](uint32_t x_id, uint32_t y_id) {
        auto A = [&]() { return Expr::BitwiseXor(Expr::Variable(x_id), Expr::Constant(~uint64_t{ 0 })); };
        auto B = [&]() { return Expr::Variable(y_id); };
        auto ult = Expr::CmpUlt(A(), B());
        auto msb_sel = Expr::Mul(std::move(ult), Expr::Constant(uint64_t{ 1 } << 63));
        auto sdiff = Expr::BitwiseOr(
            Expr::LogicalShr(Expr::Add(A(), Expr::Negate(B())), 1), std::move(msb_sel)
        );
        auto xhalf = Expr::LogicalShr(
            Expr::BitwiseXor(Expr::BitwiseXor(Expr::Variable(x_id), B()), Expr::Constant(~uint64_t{ 0 })), 1
        );
        auto t = Expr::Add(std::move(xhalf), Expr::Negate(std::move(sdiff)));
        return Expr::Add(Expr::BitwiseXor(CloneExpr(*t), B()), std::move(t));
    };
    EXPECT_TRUE(ProveEqualByRingNormalForm(*nd2(0, 2), *nd2(1, 2), 64));

    // 8. `cobra-slow-1.ll` / CAND #8: `uavg_floor` + `sdiff_half(0, x)` via `CmpEq(x, 0)` + `(~x) >> 1`:
    //    For A = (v1 ^ v0) ^ K, B = v1 ^ K:
    //    S15 = uavg_floor(~A, ~B) - (v0 >> 1) == ~A & ~B;
    //    S6 = ~(A & B);
    //    (((S15 - S6) >> 1) | (2^63 * [v0 != 0])) + ~(((S15 ^ S6) >> 1)) == -1 - (v0 & 1) + 0? Let's verify exact!
    //    Check: v0=0 -> ~0 = -1; v0=1 -> (-1>>1)|2^63 + ~(0x7fff...f) = 0xffff...f + 0x8000...0 -> wait:
    //    Actually `(((0 - x) >> 1) | (2^63 * [x != 0])) + ~((~x) >> 1) == -(x & 1) - 1`? No:
    //    `((0 - x) >> 1) + 2^63 * [x != 0] == (x >> 1) - x`, and `~((~x) >> 1) == 2^63 + (x >> 1)`,
    //    so sum == `2^63 + 2*(x >> 1) - x == 2^63 - (x & 1)` (Wait: `v0=0` -> `2^63`? Check `~((~0)>>1) = ~(2^63-1) = 2^63`!).
    //    And in `cobra-slow-1.ll`, S15^S6 = ~A&~B ^ ~(A&B) = ~(A ^ B) = ~v0, S15 - S6 = -v0!
    {
        const uint64_t K1 = 72057594054705254ULL;
        const uint64_t msb = uint64_t{ 1 } << 63;
        auto v0 = []() { return Expr::Variable(0); };
        auto v1 = []() { return Expr::Variable(1); };
        auto B  = [&]() { return Expr::BitwiseXor(v1(), Expr::Constant(K1)); };
        auto A  = [&]() { return Expr::BitwiseXor(Expr::BitwiseXor(v1(), v0()), Expr::Constant(K1)); };
        auto s6 = [&]() { return Expr::BitwiseNot(Expr::BitwiseAnd(A(), B())); };
        auto nB = [&]() { return Expr::BitwiseXor(v1(), Expr::Constant(~K1)); };
        auto nA = [&]() { return Expr::BitwiseXor(Expr::BitwiseXor(v1(), v0()), Expr::Constant(~K1)); };
        auto s10 = [&]() { return Expr::Add(nA(), nB()); };
        auto s13 = Expr::BitwiseAnd(Expr::Constant(msb), Expr::Negate(Expr::CmpUlt(s10(), nA())));
        auto s14 = Expr::BitwiseOr(std::move(s13), Expr::LogicalShr(s10(), 1));
        auto s15 = [&]() { return Expr::Add(CloneExpr(*s14), Expr::Negate(Expr::LogicalShr(v0(), 1))); };
        auto s18 = Expr::BitwiseNot(Expr::LogicalShr(Expr::BitwiseXor(s15(), s6()), 1));
        auto s20 = Expr::BitwiseXor(
            Expr::Constant(msb),
            Expr::BitwiseAnd(Expr::Constant(msb), Expr::Negate(Expr::CmpEq(v0(), Expr::Constant(0))))
        );
        auto s23 = Expr::BitwiseOr(Expr::LogicalShr(Expr::Add(s15(), Expr::Negate(s6())), 1), std::move(s20));
        auto lhs8 = Expr::Add(std::move(s23), std::move(s18));
        auto rhs8 = Expr::BitwiseNot(v0());
        EXPECT_TRUE(ProveEqualByRingNormalForm(*lhs8, *rhs8, 64));
    }

    // 9. `0x140B4D790` `verify/cobra-slow-1.ll`: `(B * 0x55555555)` with `B = A ^ C` (`A < 2^32`, `C` even),
    //    `%10 = (((B * 0x55555555) ^ A) >> 1) ^ (C >> 1) == ((B * 0x55555555) ^ B) >> 1`,
    //    `%12 = B * 0x2AAAAAAB - %10 == (B * 0x55555555) & B`,
    //    `(%12 ^ %7) + %12 == %7 == B * 0x55555555`.
    {
        const uint64_t K = 1025389602ULL;
        const uint64_t M1 = 1431655765ULL;
        const uint64_t M2 = 715827883ULL;
        auto mkA = []() {
            auto v = Expr::BitwiseAnd(Expr::Variable(0), Expr::Constant(0xFFFFFFFFULL));
            return Expr::BitwiseXor(Expr::LogicalShr(CloneExpr(*v), 9), Expr::LogicalShr(std::move(v), 4));
        };
        auto mkB = [&]() { return Expr::BitwiseXor(mkA(), Expr::Constant(K)); };
        auto mk7 = [&]() { return Expr::Mul(mkB(), Expr::Constant(M1)); };
        auto mk10 = [&]() {
            return Expr::BitwiseXor(
                Expr::LogicalShr(Expr::BitwiseXor(mk7(), mkA()), 1),
                Expr::Constant(K >> 1)
            );
        };
        auto mk12 = [&]() { return Expr::Add(Expr::Mul(mkB(), Expr::Constant(M2)), Expr::Negate(mk10())); };
        auto lhs9 = Expr::Add(Expr::BitwiseXor(mk12(), mk7()), mk12());
        auto rhs9 = mk7();
        EXPECT_TRUE(ProveEqualByRingNormalForm(*lhs9, *rhs9, 64));
    }
}

TEST(RingProof, UnivariateNullPolynomialExactSoundness) {
    // Regression test for S1: `Delta^i P(0)` already carries the `i!` factor; double-counting
    // `v_2(i!)` falsely proved non-zero polynomials equal to 0.
    auto x_x_minus_1 = []() {
        return Expr::Mul(Expr::Variable(0), Expr::Add(Expr::Variable(0), Expr::Constant(~uint64_t{ 0 })));
    };
    auto zero = []() { return Expr::Constant(0); };

    // True null polynomials mod 2^w (`2^(w-1) * x * (x - 1) == 0`):
    EXPECT_TRUE(ProveEqualByRingNormalForm(
        *Expr::Mul(Expr::Constant(uint64_t{ 1 } << 63), x_x_minus_1()), *zero(), 64
    ));
    EXPECT_TRUE(ProveEqualByRingNormalForm(
        *Expr::Mul(Expr::Constant(uint64_t{ 1 } << 7), x_x_minus_1()), *zero(), 8
    ));
    EXPECT_TRUE(ProveEqualByRingNormalForm(
        *Expr::Mul(Expr::Constant(uint64_t{ 1 } << 2), x_x_minus_1()), *zero(), 3
    ));

    // Non-zero counterexamples (`P(2) = 2^(w-1) != 0`) MUST return false!
    EXPECT_FALSE(ProveEqualByRingNormalForm(
        *Expr::Mul(Expr::Constant(uint64_t{ 1 } << 62), x_x_minus_1()), *zero(), 64
    ));
    EXPECT_FALSE(ProveEqualByRingNormalForm(
        *Expr::Mul(Expr::Constant(64), x_x_minus_1()), *zero(), 8
    ));
    EXPECT_FALSE(ProveEqualByRingNormalForm(
        *Expr::Mul(Expr::Constant(2), x_x_minus_1()), *zero(), 3
    ));

    // Degree-4 null polynomial `2^61 * x*(x-1)*(x-2)*(x-3) == 0 (mod 2^64)` vs non-zero `2^60 * ...`:
    auto falling4 = []() {
        auto f = Expr::Mul(Expr::Variable(0), Expr::Add(Expr::Variable(0), Expr::Constant(~uint64_t{ 0 })));
        f = Expr::Mul(std::move(f), Expr::Add(Expr::Variable(0), Expr::Constant(~uint64_t{ 1 })));
        return Expr::Mul(std::move(f), Expr::Add(Expr::Variable(0), Expr::Constant(~uint64_t{ 2 })));
    };
    EXPECT_TRUE(ProveEqualByRingNormalForm(
        *Expr::Mul(Expr::Constant(uint64_t{ 1 } << 61), falling4()), *zero(), 64
    ));
    EXPECT_FALSE(ProveEqualByRingNormalForm(
        *Expr::Mul(Expr::Constant(uint64_t{ 1 } << 60), falling4()), *zero(), 64
    ));
}
