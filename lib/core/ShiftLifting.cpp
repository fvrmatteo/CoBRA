#include "cobra/core/ShiftLifting.h"

#include "cobra/core/BitWidth.h"
#include "cobra/core/ExprUtils.h"

#include <algorithm>
#include <bit>
#include <utility>
#include <vector>

namespace cobra {

    namespace {

        bool IsShiftOverArithmetic(const Expr &expr) {
            return expr.kind == Expr::Kind::kShr && !IsBitwiseAtom(*expr.children[0]);
        }

        uint32_t LargestShiftOverArithmetic(const Expr &expr) {
            uint32_t largest = 0;
            if (IsShiftOverArithmetic(expr)) {
                largest = static_cast< uint32_t >(std::min< uint64_t >(expr.constant_val, 64));
            }
            for (const auto &child : expr.children) {
                largest = std::max(largest, LargestShiftOverArithmetic(*child));
            }
            return largest;
        }

        uint64_t PowerOfTwo(uint32_t shift, uint32_t bitwidth) {
            return shift >= 64 ? 0 : (1ULL << shift) & Bitmask(bitwidth);
        }

        // `2^shift * expr`.
        std::unique_ptr< Expr >
        Scale(std::unique_ptr< Expr > expr, uint32_t shift, uint32_t bitwidth) {
            if (shift == 0) { return expr; }
            if (expr->kind == Expr::Kind::kConstant) {
                return Expr::Constant(
                    ModMul(expr->constant_val, PowerOfTwo(shift, bitwidth), bitwidth)
                );
            }
            return Expr::Mul(Expr::Constant(PowerOfTwo(shift, bitwidth)), std::move(expr));
        }

        // A constant factor and the other operand of a product, when it has one.
        std::pair< const Expr *, const Expr * > ConstantFactorOf(const Expr &product) {
            if (IsConstantSubtree(*product.children[0])) {
                return { product.children[0].get(), product.children[1].get() };
            }
            if (IsConstantSubtree(*product.children[1])) {
                return { product.children[1].get(), product.children[0].get() };
            }
            return { nullptr, nullptr };
        }

        struct LinearTerm
        {
            uint64_t coeff;
            const Expr *expr;
        };

        // The terms of a sum, read through additions, negations and constant
        // factors, with the constant part kept aside.
        void CollectLinearTerms(
            const Expr &expr, uint64_t coeff, uint32_t bitwidth, std::vector< LinearTerm > &terms,
            uint64_t &constant
        ) {
            switch (expr.kind) {
                case Expr::Kind::kConstant:
                    constant = ModAdd(constant, ModMul(coeff, expr.constant_val, bitwidth), bitwidth);
                    return;
                case Expr::Kind::kAdd:
                    CollectLinearTerms(*expr.children[0], coeff, bitwidth, terms, constant);
                    CollectLinearTerms(*expr.children[1], coeff, bitwidth, terms, constant);
                    return;
                case Expr::Kind::kNeg:
                    CollectLinearTerms(
                        *expr.children[0], ModNeg(coeff, bitwidth), bitwidth, terms, constant
                    );
                    return;
                case Expr::Kind::kMul: {
                    const auto [factor, other] = ConstantFactorOf(expr);
                    if (factor != nullptr) {
                        CollectLinearTerms(
                            *other, ModMul(coeff, EvalConstantExpr(*factor, bitwidth), bitwidth),
                            bitwidth, terms, constant
                        );
                        return;
                    }
                    break;
                }
                default:
                    break;
            }
            terms.push_back({ .coeff = coeff, .expr = &expr });
        }

        // `sum mod 2` as a bitwise atom: the low bit of a sum is the parity of
        // its odd-coefficient terms and of its constant, whatever the terms
        // themselves are.
        std::unique_ptr< Expr > ParityOf(const Expr &sum, uint32_t bitwidth) {
            std::vector< LinearTerm > terms;
            uint64_t constant = 0;
            CollectLinearTerms(sum, 1, bitwidth, terms, constant);

            std::unique_ptr< Expr > parity;
            const auto fold = [&](std::unique_ptr< Expr > piece) {
                parity = parity ? Expr::BitwiseXor(std::move(parity), std::move(piece))
                                : std::move(piece);
            };
            auto is_provably_even = [](const Expr &n) -> bool {
                if (n.kind == Expr::Kind::kAnd && n.children.size() == 2) {
                    if (n.children[0]->kind == Expr::Kind::kConstant
                        && (n.children[0]->constant_val & 1ULL) == 0)
                    {
                        return true;
                    }
                    if (n.children[1]->kind == Expr::Kind::kConstant
                        && (n.children[1]->constant_val & 1ULL) == 0)
                    {
                        return true;
                    }
                }
                return false;
            };
            for (const auto &term : terms) {
                if ((term.coeff & 1) != 0 && !is_provably_even(*term.expr)) {
                    fold(CloneExpr(*term.expr));
                }
            }
            if ((constant & 1) != 0) { fold(Expr::Constant(1)); }
            if (!parity) { return Expr::Constant(0); }
            return Expr::BitwiseAnd(std::move(parity), Expr::Constant(1));
        }

        // True when some right shift in `expr` is by `shift` or less: one
        // that scaling by `2^shift` turns into a sum.
        bool HasShiftWithin(const Expr &expr, uint32_t shift) {
            if (expr.kind == Expr::Kind::kShr && expr.constant_val <= shift) { return true; }
            return std::ranges::any_of(expr.children, [shift](const auto &child) {
                return HasShiftWithin(*child, shift);
            });
        }

        // `2^shift * expr` with every shift by `shift` or less turned into a
        // sum, or null. A shift by more stays the atom it is, and so does one
        // under a bitwise operator with a non-constant sibling, which scaling
        // does not distribute into.
        std::unique_ptr< Expr > Lift(
            const Expr &expr, uint32_t shift, uint32_t bitwidth, bool under_bitwise = false
        ) {
            if (!HasShiftWithin(expr, shift)) { return Scale(CloneExpr(expr), shift, bitwidth); }

            switch (expr.kind) {
                case Expr::Kind::kAdd: {
                    auto lhs = Lift(*expr.children[0], shift, bitwidth);
                    auto rhs = Lift(*expr.children[1], shift, bitwidth);
                    if (!lhs || !rhs) { return nullptr; }
                    return Expr::Add(std::move(lhs), std::move(rhs));
                }
                case Expr::Kind::kNeg: {
                    auto operand = Lift(*expr.children[0], shift, bitwidth);
                    return operand ? Expr::Negate(std::move(operand)) : nullptr;
                }
                case Expr::Kind::kNot: {
                    // A complement over a bitwise atom is an atom; over
                    // anything else it is `-E - 1`, which scales term by term.
                    if (!HasShiftOverArithmetic(expr)) {
                        return Scale(CloneExpr(expr), shift, bitwidth);
                    }
                    auto operand = Lift(*expr.children[0], shift, bitwidth);
                    if (!operand) { return nullptr; }
                    return Expr::Add(
                        Expr::Negate(std::move(operand)),
                        Expr::Constant(ModNeg(PowerOfTwo(shift, bitwidth), bitwidth))
                    );
                }
                case Expr::Kind::kMul: {
                    const auto [factor, other] = ConstantFactorOf(expr);
                    if (factor != nullptr) {
                        auto lifted = Lift(*other, shift, bitwidth);
                        if (!lifted) { return nullptr; }
                        return Expr::Mul(
                            Expr::Constant(EvalConstantExpr(*factor, bitwidth)),
                            std::move(lifted)
                        );
                    }
                    // A product scales through one factor: the one holding the
                    // shifts, as long as the other holds none to lift.
                    const Expr &lhs   = *expr.children[0];
                    const Expr &rhs   = *expr.children[1];
                    const bool in_lhs = HasShiftWithin(lhs, shift);
                    const bool in_rhs = HasShiftWithin(rhs, shift);
                    if (in_lhs == in_rhs) { return nullptr; }
                    auto lifted = Lift(in_lhs ? lhs : rhs, shift, bitwidth);
                    if (!lifted) { return nullptr; }
                    return Expr::Mul(std::move(lifted), CloneExpr(in_lhs ? rhs : lhs));
                }
                case Expr::Kind::kShr: {
                    // 2^shift * (L >> t) == 2^(shift - t) * (L - (L mod 2^t)).
                    const Expr &operand = *expr.children[0];
                    const uint64_t amount = expr.constant_val;
                    if (amount > shift) { return Scale(CloneExpr(expr), shift, bitwidth); }
                    if (HasShiftOverArithmetic(operand) || HasShiftWithin(operand, shift)) {
                        return nullptr;
                    }
                    // Under a bitwise operator, `2^t * (L >>u t) == L & ~Bitmask(t)`
                    // identically for all `L` (arithmetic or bitwise) and preserves `L`
                    // directly as a shared arithmetic atom for downstream lifting.
                    if (IsBitwiseAtom(operand)
                        || (under_bitwise && amount == shift && amount < bitwidth))
                    {
                        const uint64_t keep_mask =
                            (~Bitmask(static_cast< uint32_t >(amount))) & Bitmask(bitwidth);
                        auto masked =
                            Expr::BitwiseAnd(CloneExpr(operand), Expr::Constant(keep_mask));
                        return Scale(
                            std::move(masked), shift - static_cast< uint32_t >(amount), bitwidth
                        );
                    }
                    std::unique_ptr< Expr > remainder;
                    if (amount == 1) {
                        remainder = ParityOf(operand, bitwidth);
                    } else if (amount < bitwidth) {
                        // Generalize beyond `amount == 1`: in a sum `2^t * Q + A`, every
                        // term whose coefficient is divisible by `2^t` vanishes modulo `2^t`.
                        // When only a single bitwise atom (or constant) remains mod `2^t`,
                        // its low `t` bits are an exact bitwise atom.
                        std::vector< LinearTerm > terms;
                        uint64_t rem_const = 0;
                        CollectLinearTerms(operand, 1, bitwidth, terms, rem_const);
                        const uint64_t low_mask = Bitmask(static_cast< uint32_t >(amount));
                        const LinearTerm *single_atom = nullptr;
                        bool exact_rem = (rem_const & low_mask) == 0;
                        for (const auto &term : terms) {
                            const uint64_t low_c = term.coeff & low_mask;
                            if (low_c == 0) {
                                continue;
                            }
                            if (low_c == 1 && IsBitwiseAtom(*term.expr) && single_atom == nullptr) {
                                single_atom = &term;
                            } else {
                                exact_rem = false;
                                break;
                            }
                        }
                        if (!exact_rem) {
                            return nullptr;
                        }
                        remainder = single_atom == nullptr
                            ? Expr::Constant(0)
                            : Expr::BitwiseAnd(CloneExpr(*single_atom->expr), Expr::Constant(low_mask));
                    } else {
                        return nullptr;
                    }
                    auto floored = Expr::Add(CloneExpr(operand), Expr::Negate(std::move(remainder)));
                    return Scale(
                        std::move(floored), shift - static_cast< uint32_t >(amount), bitwidth
                    );
                }
                case Expr::Kind::kAnd:
                case Expr::Kind::kOr:
                case Expr::Kind::kXor: {
                    // Power-of-two scaling (`* 2^shift`, i.e. `<< shift`) distributes
                    // over bitwise AND, OR, and XOR (`2^s * (L op R) == (2^s * L) op (2^s * R)`).
                    // Decline when a shift-over-arithmetic is paired with a non-constant
                    // sibling (handled by `RewriteShiftIdentities`), but allow distributing
                    // when the sibling is a constant (e.g. `((a - b) >> 1) ^ C`).
                    const bool has_const_child = IsConstantSubtree(*expr.children[0])
                        || IsConstantSubtree(*expr.children[1]);
                    if (HasShiftOverArithmetic(expr) && !has_const_child) { return nullptr; }
                    auto lhs = Lift(*expr.children[0], shift, bitwidth, /*under_bitwise=*/true);
                    auto rhs = Lift(*expr.children[1], shift, bitwidth, /*under_bitwise=*/true);
                    if (lhs && rhs
                        && (has_const_child || (IsBitwiseAtom(*lhs) && IsBitwiseAtom(*rhs))))
                    {
                        if (expr.kind == Expr::Kind::kAnd) {
                            return Expr::BitwiseAnd(std::move(lhs), std::move(rhs));
                        }
                        if (expr.kind == Expr::Kind::kOr) {
                            return Expr::BitwiseOr(std::move(lhs), std::move(rhs));
                        }
                        return Expr::BitwiseXor(std::move(lhs), std::move(rhs));
                    }
                    if (HasShiftOverArithmetic(expr)) { return nullptr; }
                    return Scale(CloneExpr(expr), shift, bitwidth);
                }
                default:
                    // Comparisons and other non-distributive ops: scaling does not
                    // distribute into them, so what they hold stays an atom - and
                    // a shift over arithmetic is no atom.
                    if (HasShiftOverArithmetic(expr)) { return nullptr; }
                    return Scale(CloneExpr(expr), shift, bitwidth);
            }
        }

    } // namespace

    bool IsBitwiseAtom(const Expr &expr) {
        switch (expr.kind) {
            case Expr::Kind::kConstant:
            case Expr::Kind::kVariable:
                return true;
            case Expr::Kind::kAnd:
            case Expr::Kind::kOr:
            case Expr::Kind::kXor:
                return IsBitwiseAtom(*expr.children[0]) && IsBitwiseAtom(*expr.children[1]);
            case Expr::Kind::kNot:
            case Expr::Kind::kShr:
                return IsBitwiseAtom(*expr.children[0]);
            default:
                return false;
        }
    }

    bool HasShiftOverArithmetic(const Expr &expr) {
        if (IsShiftOverArithmetic(expr)) { return true; }
        return std::ranges::any_of(expr.children, [](const auto &child) {
            return HasShiftOverArithmetic(*child);
        });
    }

    uint32_t DemandedWidth(uint64_t mask, uint32_t bitwidth) {
        mask &= Bitmask(bitwidth);
        if (mask == 0) { return 0; }
        return static_cast< uint32_t >(64 - std::countl_zero(mask));
    }

    std::optional< LiftedShifts > LiftShifts(const Expr &expr, uint32_t bitwidth) {
        const uint32_t shift = LargestShiftOverArithmetic(expr);
        if (shift == 0 || shift >= bitwidth) { return std::nullopt; }
        auto scaled = Lift(expr, shift, bitwidth);
        if (!scaled) { return std::nullopt; }
        return LiftedShifts{ .scaled = std::move(scaled), .shift = shift };
    }

    std::unique_ptr< Expr > DivideByPowerOfTwo(
        const Expr &expr, uint32_t shift, uint32_t bitwidth, uint32_t exact_width
    ) {
        if (shift == 0) { return CloneExpr(expr); }
        if (shift >= bitwidth) { return nullptr; }
        const uint64_t low   = Bitmask(shift);
        const uint32_t width = exact_width == 0 || exact_width > bitwidth ? bitwidth : exact_width;

        // Exact as a signed quotient, so `-2 * a` divides to `-a` rather than
        // to a large positive coefficient.
        const auto quotient = [&](uint64_t value) -> std::optional< uint64_t > {
            if ((value & low) != 0) { return std::nullopt; }
            return static_cast< uint64_t >(SignExtend(value & Bitmask(width), width) >> shift)
                & Bitmask(bitwidth);
        };

        switch (expr.kind) {
            case Expr::Kind::kConstant: {
                const auto q = quotient(expr.constant_val);
                return q ? Expr::Constant(*q) : nullptr;
            }
            case Expr::Kind::kAdd: {
                auto lhs = DivideByPowerOfTwo(*expr.children[0], shift, bitwidth, width);
                auto rhs = DivideByPowerOfTwo(*expr.children[1], shift, bitwidth, width);
                if (!lhs || !rhs) { return nullptr; }
                return Expr::Add(std::move(lhs), std::move(rhs));
            }
            case Expr::Kind::kNeg: {
                auto operand = DivideByPowerOfTwo(*expr.children[0], shift, bitwidth, width);
                return operand ? Expr::Negate(std::move(operand)) : nullptr;
            }
            case Expr::Kind::kMul: {
                const auto [factor, other] = ConstantFactorOf(expr);
                if (factor == nullptr) { return nullptr; }
                const uint64_t coefficient = EvalConstantExpr(*factor, bitwidth);
                if (const auto q = quotient(coefficient)) {
                    return ApplyCoefficient(CloneExpr(*other), *q, bitwidth);
                }
                // `3 * (2 * x)`: the factor of two is in the operand.
                auto inner = DivideByPowerOfTwo(*other, shift, bitwidth, width);
                if (!inner) { return nullptr; }
                return ApplyCoefficient(std::move(inner), coefficient, bitwidth);
            }
            case Expr::Kind::kAnd: {
                // `E & M` with the low `shift` bits of `M` clear is
                // `((E >> shift) & (M >> shift)) * 2^shift`.
                const Expr *mask_side = IsConstantSubtree(*expr.children[1])
                    ? expr.children[1].get()
                    : IsConstantSubtree(*expr.children[0]) ? expr.children[0].get()
                                                           : nullptr;
                if (mask_side == nullptr) { return nullptr; }
                const Expr &operand =
                    mask_side == expr.children[1].get() ? *expr.children[0] : *expr.children[1];
                const uint64_t mask = EvalConstantExpr(*mask_side, bitwidth);
                if ((mask & low) != 0) { return nullptr; }
                if (auto exact = DivideByPowerOfTwo(operand, shift, bitwidth, width)) {
                    return Expr::BitwiseAnd(std::move(exact), Expr::Constant(mask >> shift));
                }
                return Expr::BitwiseAnd(
                    Expr::LogicalShr(CloneExpr(operand), shift), Expr::Constant(mask >> shift)
                );
            }
            default:
                return nullptr;
        }
    }

    namespace {

        bool HasComparison(const Expr &e) {
            if (e.kind == Expr::Kind::kCmpEq || e.kind == Expr::Kind::kCmpUlt
                || e.kind == Expr::Kind::kCmpSlt)
            {
                return true;
            }
            return std::ranges::any_of(e.children, [](const auto &c) { return HasComparison(*c); });
        }

        bool IsConstantEqual(const Expr &e, uint64_t target, uint32_t bitwidth) {
            return IsConstantSubtree(e)
                && (EvalConstantExpr(e, bitwidth) & Bitmask(bitwidth))
                == (target & Bitmask(bitwidth));
        }

        // Matches an expression representing `cmp ? 2^(W-1) : 0` (the MSB carry/borrow
        // term emitted by `MBADetector` for `select(cmp, 2^(W-1), 0)`). Returns `cmp`
        // (and sets `inverted = true` if the select chooses `2^(W-1)` when `cmp == 0`).
        const Expr *MatchMsbCarrySelect(const Expr &node, uint32_t bitwidth, bool &inverted) {
            inverted = false;
            if (bitwidth < 2 || bitwidth > 64) { return nullptr; }
            const uint64_t msb = uint64_t{ 1 } << (bitwidth - 1);
            const Expr *cur    = &node;
            // Unwrap outer negation (`-msb == msb` mod 2^W) and `0 ^ X`.
            while (true) {
                if (cur->kind == Expr::Kind::kNeg && cur->children.size() == 1) {
                    cur = cur->children[0].get();
                    continue;
                }
                if (cur->kind == Expr::Kind::kXor && cur->children.size() == 2) {
                    if (IsConstantEqual(*cur->children[0], 0, bitwidth)) {
                        cur = cur->children[1].get();
                        continue;
                    }
                    if (IsConstantEqual(*cur->children[1], 0, bitwidth)) {
                        cur = cur->children[0].get();
                        continue;
                    }
                    // `msb ^ (msb & -cmp)` == `select(cmp, 0, msb)`.
                    if (IsConstantEqual(*cur->children[0], msb, bitwidth)) {
                        inverted = !inverted;
                        cur      = cur->children[1].get();
                        continue;
                    }
                    if (IsConstantEqual(*cur->children[1], msb, bitwidth)) {
                        inverted = !inverted;
                        cur      = cur->children[0].get();
                        continue;
                    }
                }
                break;
            }
            const auto extract_cond = [&](const Expr &e) -> const Expr * {
                const Expr *inner = &e;
                if (inner->kind == Expr::Kind::kNeg && inner->children.size() == 1) {
                    inner = inner->children[0].get();
                }
                if (inner->kind == Expr::Kind::kXor && inner->children.size() == 2) {
                    if (IsConstantEqual(*inner->children[0], 1, bitwidth)) {
                        inverted = !inverted;
                        inner    = inner->children[1].get();
                    } else if (IsConstantEqual(*inner->children[1], 1, bitwidth)) {
                        inverted = !inverted;
                        inner    = inner->children[0].get();
                    }
                }
                if (inner->kind == Expr::Kind::kCmpUlt || inner->kind == Expr::Kind::kCmpEq
                    || inner->kind == Expr::Kind::kCmpSlt)
                {
                    return inner;
                }
                return nullptr;
            };
            // `msb & -cmp` or `msb * cmp`.
            if ((cur->kind == Expr::Kind::kAnd || cur->kind == Expr::Kind::kMul)
                && cur->children.size() == 2)
            {
                for (size_t side = 0; side < 2; ++side) {
                    if (IsConstantEqual(*cur->children[side], msb, bitwidth)) {
                        return extract_cond(*cur->children[1 - side]);
                    }
                }
            }
            return nullptr;
        }

        // Extracts `(a, b, is_sub)` from `sum` (`a + b` or `a - b`).
        struct TwoTermSum
        {
            const Expr *a = nullptr;
            const Expr *b = nullptr;
            bool is_sub   = false;
        };

        std::optional< TwoTermSum > MatchTwoTermSum(const Expr &sum) {
            if (sum.kind != Expr::Kind::kAdd || sum.children.size() != 2) { return std::nullopt; }
            const Expr &l = *sum.children[0];
            const Expr &r = *sum.children[1];
            if (r.kind == Expr::Kind::kNeg && r.children.size() == 1) {
                return TwoTermSum{ .a = &l, .b = r.children[0].get(), .is_sub = true };
            }
            if (l.kind == Expr::Kind::kNeg && l.children.size() == 1) {
                return TwoTermSum{ .a = &r, .b = l.children[0].get(), .is_sub = true };
            }
            return TwoTermSum{ .a = &l, .b = &r, .is_sub = false };
        }

        bool IsBitwiseNotOf(const Expr &node, const Expr &target, uint32_t bitwidth) {
            if (node.kind == Expr::Kind::kNot && node.children.size() == 1) {
                return ExprStructurallyEqual(*node.children[0], target);
            }
            if (node.kind == Expr::Kind::kXor && node.children.size() == 2) {
                const uint64_t all_ones = Bitmask(bitwidth);
                return (ExprStructurallyEqual(*node.children[0], target)
                        && IsConstantEqual(*node.children[1], all_ones, bitwidth))
                    || (ExprStructurallyEqual(*node.children[1], target)
                        && IsConstantEqual(*node.children[0], all_ones, bitwidth));
            }
            return false;
        }

        // Checks whether `cmp` (with optional inversion) equals the overflow carry
        // of `a + b` (`(a + b) <u a`, `(a + b) <u b`, `a >u ~b`, `b >u ~a`,
        // `a >u ~C`, `!(a <u -C)`, or `a == -1` when `b == a & 1`)
        // or the borrow of `a - b` (`a <u b`).
        bool MatchesHalfAdderCarry(
            const Expr &sum, const TwoTermSum &terms, const Expr &cmp, bool inverted,
            uint32_t bitwidth
        ) {
            const uint64_t full = Bitmask(bitwidth);
            if (terms.is_sub) {
                return !inverted && cmp.kind == Expr::Kind::kCmpUlt && cmp.children.size() == 2
                    && ExprStructurallyEqual(*cmp.children[0], *terms.a)
                    && ExprStructurallyEqual(*cmp.children[1], *terms.b);
            }
            if (cmp.kind == Expr::Kind::kCmpUlt && cmp.children.size() == 2) {
                const Expr &cl = *cmp.children[0];
                const Expr &cr = *cmp.children[1];
                if (!inverted) {
                    const bool lhs_is_sum = ExprStructurallyEqual(cl, sum)
                        || (cl.kind == Expr::Kind::kAdd && cl.children.size() == 2
                            && ExprStructurallyEqual(*cl.children[0], *terms.b)
                            && ExprStructurallyEqual(*cl.children[1], *terms.a));
                    if (lhs_is_sum
                        && (ExprStructurallyEqual(cr, *terms.a)
                            || ExprStructurallyEqual(cr, *terms.b)))
                    {
                        return true;
                    }
                    // `a >u ~b` or `b >u ~a` (overflow of `a + b`).
                    if ((IsBitwiseNotOf(cl, *terms.b, bitwidth)
                         && ExprStructurallyEqual(cr, *terms.a))
                        || (IsBitwiseNotOf(cl, *terms.a, bitwidth)
                            && ExprStructurallyEqual(cr, *terms.b)))
                    {
                        return true;
                    }
                    // Constant operand: `a + C` overflows iff `a >u ~C` (i.e. `~C <u a`), for `C != 0`.
                    for (int side = 0; side < 2; ++side) {
                        const Expr &c_term = side == 0 ? *terms.b : *terms.a;
                        const Expr &v_term = side == 0 ? *terms.a : *terms.b;
                        if (IsConstantSubtree(c_term)) {
                            const uint64_t cv = EvalConstantExpr(c_term, bitwidth) & full;
                            if (cv != 0 && IsConstantEqual(cl, (~cv) & full, bitwidth)
                                && ExprStructurallyEqual(cr, v_term))
                            {
                                return true;
                            }
                        }
                    }
                } else {
                    // Inverted: `!(a <u -C)` == `a >=u -C` (overflow of `a + C`, for `C != 0`).
                    for (int side = 0; side < 2; ++side) {
                        const Expr &c_term = side == 0 ? *terms.b : *terms.a;
                        const Expr &v_term = side == 0 ? *terms.a : *terms.b;
                        if (IsConstantSubtree(c_term)) {
                            const uint64_t cv = EvalConstantExpr(c_term, bitwidth) & full;
                            if (cv != 0 && ExprStructurallyEqual(cl, v_term)
                                && IsConstantEqual(cr, ModNeg(cv, bitwidth), bitwidth))
                            {
                                return true;
                            }
                        }
                    }
                }
            }
            if (inverted) { return false; }
            // Special case: `a + (a & 1)` overflows iff `a == Bitmask(W)`.
            if (cmp.kind == Expr::Kind::kCmpEq && cmp.children.size() == 2) {
                const auto is_low_bit_of = [&](const Expr &maybe_mask, const Expr &base) {
                    if (maybe_mask.kind != Expr::Kind::kAnd || maybe_mask.children.size() != 2) {
                        return false;
                    }
                    return (ExprStructurallyEqual(*maybe_mask.children[0], base)
                            && IsConstantEqual(*maybe_mask.children[1], 1, bitwidth))
                        || (ExprStructurallyEqual(*maybe_mask.children[1], base)
                            && IsConstantEqual(*maybe_mask.children[0], 1, bitwidth));
                };
                const Expr *base = is_low_bit_of(*terms.b, *terms.a) ? terms.a
                    : is_low_bit_of(*terms.a, *terms.b)              ? terms.b
                                                                     : nullptr;
                if (base != nullptr) {
                    if ((ExprStructurallyEqual(*cmp.children[0], *base)
                         && IsConstantEqual(*cmp.children[1], full, bitwidth))
                        || (ExprStructurallyEqual(*cmp.children[1], *base)
                            && IsConstantEqual(*cmp.children[0], full, bitwidth)))
                    {
                        return true;
                    }
                }
            }
            return false;
        }

        // Matches the ceiling-average RCR-1 form:
        // `lshr(a + b + ((a ^ b) & 1), 1)` paired with `!(b <u ~a)` (i.e. `b >=u ~a`),
        // which equals `(a | b) - lshr(a ^ b, 1)` identically for all `(a, b)`.
        std::unique_ptr< Expr > MatchCeilAverageExpansion(
            const Expr &sum, const Expr &cmp, bool inverted, uint32_t bitwidth
        ) {
            if (!inverted || cmp.kind != Expr::Kind::kCmpUlt || cmp.children.size() != 2) {
                return nullptr;
            }
            std::vector< LinearTerm > terms;
            uint64_t constant = 0;
            CollectLinearTerms(sum, 1, bitwidth, terms, constant);
            if (constant != 0 || terms.size() != 3) {
                return nullptr;
            }
            for (const auto &t : terms) {
                if (t.coeff != 1) { return nullptr; }
            }
            for (size_t pi = 0; pi < 3; ++pi) {
                const Expr &par = *terms[pi].expr;
                if (par.kind != Expr::Kind::kAnd || par.children.size() != 2) { continue; }
                const Expr *xnode = nullptr;
                if (IsConstantEqual(*par.children[1], 1, bitwidth)) {
                    xnode = par.children[0].get();
                } else if (IsConstantEqual(*par.children[0], 1, bitwidth)) {
                    xnode = par.children[1].get();
                }
                if (xnode == nullptr || xnode->kind != Expr::Kind::kXor || xnode->children.size() != 2) {
                    continue;
                }
                const Expr *a = terms[(pi + 1) % 3].expr;
                const Expr *b = terms[(pi + 2) % 3].expr;
                const bool xor_matches =
                    (ExprStructurallyEqual(*xnode->children[0], *a)
                     && ExprStructurallyEqual(*xnode->children[1], *b))
                    || (ExprStructurallyEqual(*xnode->children[0], *b)
                        && ExprStructurallyEqual(*xnode->children[1], *a));
                if (!xor_matches) { continue; }
                const Expr &cl = *cmp.children[0];
                const Expr &cr = *cmp.children[1];
                if ((ExprStructurallyEqual(cl, *b) && IsBitwiseNotOf(cr, *a, bitwidth))
                    || (ExprStructurallyEqual(cl, *a) && IsBitwiseNotOf(cr, *b, bitwidth)))
                {
                    return Expr::Add(
                        Expr::BitwiseOr(CloneExpr(*a), CloneExpr(*b)),
                        Expr::Negate(Expr::LogicalShr(
                            Expr::BitwiseXor(CloneExpr(*a), CloneExpr(*b)), 1
                        ))
                    );
                }
            }
            return nullptr;
        }

        std::unique_ptr< Expr > BuildHalfAdderExpanded(const TwoTermSum &terms) {
            if (terms.is_sub) {
                // `lshr(a ^ b, 1) - (~a & b)`.
                return Expr::Add(
                    Expr::LogicalShr(
                        Expr::BitwiseXor(CloneExpr(*terms.a), CloneExpr(*terms.b)), 1
                    ),
                    Expr::Negate(
                        Expr::BitwiseAnd(Expr::BitwiseNot(CloneExpr(*terms.a)), CloneExpr(*terms.b))
                    )
                );
            }
            // `(a & b) + lshr(a ^ b, 1)`.
            return Expr::Add(
                Expr::BitwiseAnd(CloneExpr(*terms.a), CloneExpr(*terms.b)),
                Expr::LogicalShr(Expr::BitwiseXor(CloneExpr(*terms.a), CloneExpr(*terms.b)), 1)
            );
        }

        uint32_t SmallNodeCount(const Expr &e, uint32_t cap) {
            uint32_t count = 1;
            for (const auto &c : e.children) {
                if (count > cap) { return count; }
                count += SmallNodeCount(*c, cap - count);
            }
            return count;
        }

        struct SignedTerm
        {
            bool neg = false;
            std::unique_ptr< Expr > expr;
        };

        void FlattenAdditive(const Expr &node, bool neg, std::vector< SignedTerm > &out) {
            if (node.kind == Expr::Kind::kAdd && node.children.size() == 2) {
                FlattenAdditive(*node.children[0], neg, out);
                FlattenAdditive(*node.children[1], neg, out);
                return;
            }
            if (node.kind == Expr::Kind::kNeg && node.children.size() == 1) {
                FlattenAdditive(*node.children[0], !neg, out);
                return;
            }
            out.push_back(SignedTerm{ .neg = neg, .expr = CloneExpr(node) });
        }

        std::unique_ptr< Expr > RebuildAdditive(std::vector< SignedTerm > &terms) {
            std::unique_ptr< Expr > acc;
            for (auto &t : terms) {
                if (!t.expr) { continue; }
                auto piece = t.neg ? Expr::Negate(std::move(t.expr)) : std::move(t.expr);
                acc = acc ? Expr::Add(std::move(acc), std::move(piece)) : std::move(piece);
            }
            return acc ? std::move(acc) : Expr::Constant(0);
        }

        bool ContainsMatchingHalfAdderShift(
            const Expr &node, const Expr &cmp, bool inverted, uint32_t bitwidth
        ) {
            if (node.kind == Expr::Kind::kAdd && node.children.size() == 2) {
                return ContainsMatchingHalfAdderShift(*node.children[0], cmp, inverted, bitwidth)
                    || ContainsMatchingHalfAdderShift(*node.children[1], cmp, inverted, bitwidth);
            }
            if (node.kind == Expr::Kind::kNeg && node.children.size() == 1) {
                return ContainsMatchingHalfAdderShift(*node.children[0], cmp, inverted, bitwidth);
            }
            if (node.kind == Expr::Kind::kShr && node.constant_val == 1 && node.children.size() == 1) {
                if (auto two = MatchTwoTermSum(*node.children[0]);
                    two.has_value()
                    && MatchesHalfAdderCarry(*node.children[0], *two, cmp, inverted, bitwidth))
                {
                    return true;
                }
                if (MatchCeilAverageExpansion(*node.children[0], cmp, inverted, bitwidth) != nullptr) {
                    return true;
                }
            }
            return false;
        }

        // Matches `((X * 2^s) & (Bitmask(k) << s))` (or `X & Bitmask(k)` when `s == 0`).
        bool MatchesShiftedLowMask(
            const Expr &node, const Expr &base, uint32_t k, uint32_t s, uint32_t bitwidth
        ) {
            if (node.kind != Expr::Kind::kAnd || node.children.size() != 2) { return false; }
            const uint64_t shifted_mask = (Bitmask(k) << s) & Bitmask(bitwidth);
            const Expr *inner           = nullptr;
            if (IsConstantEqual(*node.children[1], shifted_mask, bitwidth)) {
                inner = node.children[0].get();
            } else if (IsConstantEqual(*node.children[0], shifted_mask, bitwidth)) {
                inner = node.children[1].get();
            }
            if (inner == nullptr) { return false; }
            if (s == 0) { return ExprStructurallyEqual(*inner, base); }
            if (inner->kind != Expr::Kind::kMul || inner->children.size() != 2) { return false; }
            const uint64_t scale = PowerOfTwo(s, bitwidth);
            return (IsConstantEqual(*inner->children[0], scale, bitwidth)
                    && ExprStructurallyEqual(*inner->children[1], base))
                || (IsConstantEqual(*inner->children[1], scale, bitwidth)
                    && ExprStructurallyEqual(*inner->children[0], base));
        }

        std::unique_ptr< Expr > RewriteShiftIdentitiesRec(
            const Expr &expr, uint64_t demanded, uint32_t bitwidth, bool &changed,
            bool &strictly_reduced, unsigned depth, bool rcr1_only = false
        ) {
            const uint64_t full = Bitmask(bitwidth);
            demanded &= full;
            if (demanded == 0 || depth > 48) { return CloneExpr(expr); }
            const uint32_t top_w = DemandedWidth(demanded, bitwidth);
            const uint64_t msb   = uint64_t{ 1 } << (bitwidth - 1);
            const uint64_t carry_demand = Bitmask(top_w);

            // 1. `lshr(a ± b, 1)` under `or` / `xor` paired with MSB carry select.
            if ((expr.kind == Expr::Kind::kOr || expr.kind == Expr::Kind::kXor)
                && expr.children.size() == 2)
            {
                for (size_t side = 0; side < 2; ++side) {
                    const Expr &sh = *expr.children[side];
                    const Expr &ca = *expr.children[1 - side];
                    if (sh.kind == Expr::Kind::kShr && sh.constant_val == 1
                        && sh.children.size() == 1)
                    {
                        bool inverted = false;
                        if (const Expr *cmp = MatchMsbCarrySelect(ca, bitwidth, inverted)) {
                            if (SmallNodeCount(*sh.children[0], 64) <= 64) {
                                if (auto ceil_exp = MatchCeilAverageExpansion(
                                        *sh.children[0], *cmp, inverted, bitwidth
                                    ))
                                {
                                    changed = true;
                                    return RewriteShiftIdentitiesRec(
                                        *ceil_exp, demanded, bitwidth, changed, strictly_reduced,
                                        depth + 1, rcr1_only
                                    );
                                }
                                if (auto two = MatchTwoTermSum(*sh.children[0]);
                                    two.has_value()
                                    && MatchesHalfAdderCarry(
                                        *sh.children[0], *two, *cmp, inverted, bitwidth
                                    ))
                                {
                                    changed = true;
                                    auto expanded = BuildHalfAdderExpanded(*two);
                                    return RewriteShiftIdentitiesRec(
                                        *expanded, demanded, bitwidth, changed, strictly_reduced,
                                        depth + 1, rcr1_only
                                    );
                                }
                            }
                        }
                    }
                }
            }

            // 2. Additive chain: MSB-XOR commutation, RCR-1 half-adder pairing, and
            //    carry-rounding merge `(((x << s) & (M << s)) + (c << s)) >> (s + k) + (x >> k)`.
            if (expr.kind == Expr::Kind::kAdd && expr.children.size() == 2) {
                std::vector< SignedTerm > terms;
                FlattenAdditive(expr, false, terms);

                // First push any MSB carry select across `(X ^ C)` if `X` contains its
                // matching `lshr(a ± b, 1)` (`(X ^ C) + M == (X + M) ^ C` since `M` is
                // MSB-only and never generates a carry).
                for (size_t i = 0; i < terms.size(); ++i) {
                    if (!terms[i].expr) { continue; }
                    bool inv = false;
                    const Expr *cmp = MatchMsbCarrySelect(*terms[i].expr, bitwidth, inv);
                    if (cmp == nullptr) { continue; }
                    for (size_t j = 0; j < terms.size(); ++j) {
                        if (i == j || !terms[j].expr || terms[j].neg
                            || terms[j].expr->kind != Expr::Kind::kXor
                            || terms[j].expr->children.size() != 2)
                        {
                            continue;
                        }
                        const Expr *inner_x = nullptr;
                        const Expr *xor_c   = nullptr;
                        if (IsConstantSubtree(*terms[j].expr->children[1])) {
                            inner_x = terms[j].expr->children[0].get();
                            xor_c   = terms[j].expr->children[1].get();
                        } else if (IsConstantSubtree(*terms[j].expr->children[0])) {
                            inner_x = terms[j].expr->children[1].get();
                            xor_c   = terms[j].expr->children[0].get();
                        }
                        if (inner_x != nullptr
                            && ContainsMatchingHalfAdderShift(*inner_x, *cmp, inv, bitwidth))
                        {
                            auto pushed = Expr::BitwiseXor(
                                Expr::Add(CloneExpr(*inner_x), std::move(terms[i].expr)),
                                CloneExpr(*xor_c)
                            );
                            terms[j].expr = std::move(pushed);
                            terms[i].expr.reset();
                            changed = true;
                            auto rebuilt = RebuildAdditive(terms);
                            return RewriteShiftIdentitiesRec(
                                *rebuilt, demanded, bitwidth, changed, strictly_reduced, depth + 1,
                                rcr1_only
                            );
                        }
                    }
                }

                bool local_changed = false;
                // 2a. Pair `± lshr(a ± b, 1)` with `± select(carry, 2^(W-1), 0)`.
                for (size_t i = 0; i < terms.size(); ++i) {
                    if (!terms[i].expr || terms[i].expr->kind != Expr::Kind::kShr
                        || terms[i].expr->constant_val != 1
                        || terms[i].expr->children.size() != 1)
                    {
                        continue;
                    }
                    const Expr &sum = *terms[i].expr->children[0];
                    if (SmallNodeCount(sum, 64) > 64) { continue; }
                    auto two = MatchTwoTermSum(sum);
                    for (size_t j = 0; j < terms.size(); ++j) {
                        if (i == j || !terms[j].expr) { continue; }
                        bool inv = false;
                        if (const Expr *cmp = MatchMsbCarrySelect(*terms[j].expr, bitwidth, inv);
                            cmp != nullptr)
                        {
                            if (auto ceil_exp = MatchCeilAverageExpansion(sum, *cmp, inv, bitwidth)) {
                                terms[i].expr = std::move(ceil_exp);
                                terms[j].expr.reset();
                                local_changed = true;
                                break;
                            }
                            if (two.has_value()
                                && MatchesHalfAdderCarry(sum, *two, *cmp, inv, bitwidth))
                            {
                                terms[i].expr = BuildHalfAdderExpanded(*two);
                                terms[j].expr.reset();
                                local_changed = true;
                                break;
                            }
                        }
                    }
                }

                // 2b. Carry-rounding merge:
                //     `lshr(((X * 2^s) & (M << s)) + (c * 2^s), s + k) + lshr(X, k)`
                //     -> `lshr(X + c, k)` when `top_w + k <= bitwidth`,
                //     plus ceiling-division indicator:
                //     `(((-(X & M)) >>u s) & 1) + (X >>u k)` -> `(X + M) >>u k`
                //     for `M = Bitmask(k)`, `k <= s < bitwidth`, `top_w + k <= bitwidth`.
                for (size_t i = 0; !rcr1_only && i < terms.size(); ++i) {
                    if (!terms[i].expr) { continue; }
                    // Ceiling-division remainder indicator `((-(X & M)) >>u s) & 1`.
                    if (terms[i].expr->kind == Expr::Kind::kAnd
                        && terms[i].expr->children.size() == 2)
                    {
                        const Expr *shr_e = nullptr;
                        if (IsConstantEqual(*terms[i].expr->children[1], 1, bitwidth)) {
                            shr_e = terms[i].expr->children[0].get();
                        } else if (IsConstantEqual(*terms[i].expr->children[0], 1, bitwidth)) {
                            shr_e = terms[i].expr->children[1].get();
                        }
                        if (shr_e != nullptr && shr_e->kind == Expr::Kind::kShr
                            && shr_e->children.size() == 1 && shr_e->constant_val >= 1
                            && shr_e->constant_val < bitwidth
                            && shr_e->children[0]->kind == Expr::Kind::kNeg
                            && shr_e->children[0]->children.size() == 1)
                        {
                            const Expr &neg_in = *shr_e->children[0]->children[0];
                            if (neg_in.kind == Expr::Kind::kAnd && neg_in.children.size() == 2) {
                                const Expr *rem_base = nullptr;
                                uint64_t rem_mask    = 0;
                                if (IsConstantSubtree(*neg_in.children[1])) {
                                    rem_base = neg_in.children[0].get();
                                    rem_mask = EvalConstantExpr(*neg_in.children[1], bitwidth) & full;
                                } else if (IsConstantSubtree(*neg_in.children[0])) {
                                    rem_base = neg_in.children[1].get();
                                    rem_mask = EvalConstantExpr(*neg_in.children[0], bitwidth) & full;
                                }
                                if (rem_base != nullptr && rem_mask != 0
                                    && ((rem_mask + 1ULL) & rem_mask) == 0)
                                {
                                    const auto k =
                                        static_cast< uint32_t >(std::popcount(rem_mask));
                                    if (k <= shr_e->constant_val && top_w + k <= bitwidth) {
                                        for (size_t j = 0; j < terms.size(); ++j) {
                                            if (i == j || !terms[j].expr
                                                || terms[j].neg != terms[i].neg
                                                || terms[j].expr->kind != Expr::Kind::kShr
                                                || terms[j].expr->constant_val != k
                                                || terms[j].expr->children.size() != 1)
                                            {
                                                continue;
                                            }
                                            if (ExprStructurallyEqual(
                                                    *terms[j].expr->children[0], *rem_base
                                                ))
                                            {
                                                terms[j].expr = Expr::LogicalShr(
                                                    Expr::Add(
                                                        CloneExpr(*rem_base),
                                                        Expr::Constant(rem_mask)
                                                    ),
                                                    k
                                                );
                                                terms[i].expr.reset();
                                                local_changed    = true;
                                                strictly_reduced = true;
                                                break;
                                            }
                                        }
                                        if (!terms[i].expr) { continue; }
                                    }
                                }
                            }
                        }
                    }
                    if (terms[i].expr->kind != Expr::Kind::kShr
                        || terms[i].expr->children.size() != 1)
                    {
                        continue;
                    }
                    const uint64_t shift_i = terms[i].expr->constant_val;
                    if (shift_i == 0 || shift_i >= bitwidth) { continue; }
                    const Expr &inner_i = *terms[i].expr->children[0];
                    if (inner_i.kind != Expr::Kind::kAdd || inner_i.children.size() != 2) {
                        continue;
                    }
                    // Single-variable form: `((X * 2^s) & (M << s)) + (c << s)`.
                    const Expr *add_var   = nullptr;
                    const Expr *add_const = nullptr;
                    if (IsConstantSubtree(*inner_i.children[1])) {
                        add_var   = inner_i.children[0].get();
                        add_const = inner_i.children[1].get();
                    } else if (IsConstantSubtree(*inner_i.children[0])) {
                        add_var   = inner_i.children[1].get();
                        add_const = inner_i.children[0].get();
                    }
                    if (add_var != nullptr && add_const != nullptr) {
                        const uint64_t c_val = EvalConstantExpr(*add_const, bitwidth) & full;
                        for (size_t j = 0; j < terms.size(); ++j) {
                            if (i == j || !terms[j].expr || terms[j].neg != terms[i].neg
                                || terms[j].expr->kind != Expr::Kind::kShr
                                || terms[j].expr->children.size() != 1)
                            {
                                continue;
                            }
                            const uint64_t k = terms[j].expr->constant_val;
                            if (k == 0 || k > shift_i || top_w + k > bitwidth) { continue; }
                            const auto s            = static_cast< uint32_t >(shift_i - k);
                            const uint64_t sh_mask  = (Bitmask(static_cast< uint32_t >(k)) << s) & full;
                            if ((c_val & ~sh_mask) != 0) { continue; }
                            const Expr &base_x = *terms[j].expr->children[0];
                            if (MatchesShiftedLowMask(
                                    *add_var, base_x, static_cast< uint32_t >(k), s, bitwidth
                                ))
                            {
                                const uint64_t c = c_val >> s;
                                terms[j].expr = Expr::LogicalShr(
                                    Expr::Add(CloneExpr(base_x), Expr::Constant(c)), k
                                );
                                terms[i].expr.reset();
                                local_changed    = true;
                                strictly_reduced = true;
                                break;
                            }
                        }
                    } else if (top_w + shift_i <= bitwidth) {
                        // Two-variable form: `((X & M) + (Y & M)) >> k + (X >> k) + (Y >> k)`
                        // -> `(X + Y) >> k`.
                        const auto k = static_cast< uint32_t >(shift_i);
                        size_t jx    = terms.size();
                        size_t jy    = terms.size();
                        for (size_t j = 0; j < terms.size(); ++j) {
                            if (i == j || !terms[j].expr || terms[j].neg != terms[i].neg
                                || terms[j].expr->kind != Expr::Kind::kShr
                                || terms[j].expr->constant_val != k
                                || terms[j].expr->children.size() != 1)
                            {
                                continue;
                            }
                            const Expr &cand_base = *terms[j].expr->children[0];
                            if (jx == terms.size()
                                && MatchesShiftedLowMask(*inner_i.children[0], cand_base, k, 0, bitwidth))
                            {
                                jx = j;
                            } else if (jy == terms.size()
                                       && MatchesShiftedLowMask(
                                           *inner_i.children[1], cand_base, k, 0, bitwidth
                                       ))
                            {
                                jy = j;
                            }
                        }
                        if (jx < terms.size() && jy < terms.size()) {
                            terms[jx].expr = Expr::LogicalShr(
                                Expr::Add(
                                    CloneExpr(*terms[jx].expr->children[0]),
                                    CloneExpr(*terms[jy].expr->children[0])
                                ),
                                k
                            );
                            terms[jy].expr.reset();
                            terms[i].expr.reset();
                            local_changed    = true;
                            strictly_reduced = true;
                        }
                    }
                }

                // 2c. Exact unit-step average identities (valid for ALL `y` at width `W`):
                //     `((y - 1) >>u 1) + (y >>u 1) == (y - 1) & (y | Bitmask(W - 1))`
                //       (and `== y - 1` whenever bit `W - 1` is undemanded)
                //     `((y + 1) >>u 1) + (y >>u 1) == y & ((y + 1) | Bitmask(W - 1))`
                //       (and `== y` whenever bit `W - 1` is undemanded)
                for (size_t i = 0; !rcr1_only && i < terms.size(); ++i) {
                    if (!terms[i].expr || terms[i].expr->kind != Expr::Kind::kShr
                        || terms[i].expr->constant_val != 1 || terms[i].expr->children.size() != 1)
                    {
                        continue;
                    }
                    const Expr &inner_i = *terms[i].expr->children[0];
                    if (inner_i.kind != Expr::Kind::kAdd || inner_i.children.size() != 2) {
                        continue;
                    }
                    const Expr *y_expr = nullptr;
                    uint64_t delta     = 0;
                    if (IsConstantSubtree(*inner_i.children[1])) {
                        y_expr = inner_i.children[0].get();
                        delta  = EvalConstantExpr(*inner_i.children[1], bitwidth) & full;
                    } else if (IsConstantSubtree(*inner_i.children[0])) {
                        y_expr = inner_i.children[1].get();
                        delta  = EvalConstantExpr(*inner_i.children[0], bitwidth) & full;
                    }
                    if (y_expr == nullptr || (delta != full && delta != 1)) { continue; }
                    for (size_t j = 0; j < terms.size(); ++j) {
                        if (i == j || !terms[j].expr || terms[j].neg != terms[i].neg
                            || terms[j].expr->kind != Expr::Kind::kShr
                            || terms[j].expr->constant_val != 1
                            || terms[j].expr->children.size() != 1)
                        {
                            continue;
                        }
                        if (!ExprStructurallyEqual(*terms[j].expr->children[0], *y_expr)) {
                            continue;
                        }
                        const uint64_t low_bits = Bitmask(bitwidth - 1);
                        if (delta == full) {
                            auto y_minus_1 = Expr::Add(CloneExpr(*y_expr), Expr::Constant(full));
                            if ((demanded & msb) == 0) {
                                terms[j].expr = std::move(y_minus_1);
                            } else {
                                terms[j].expr = Expr::BitwiseAnd(
                                    std::move(y_minus_1),
                                    Expr::BitwiseOr(CloneExpr(*y_expr), Expr::Constant(low_bits))
                                );
                            }
                        } else {
                            if ((demanded & msb) == 0) {
                                terms[j].expr = CloneExpr(*y_expr);
                            } else {
                                auto y_plus_1 = Expr::Add(CloneExpr(*y_expr), Expr::Constant(1));
                                terms[j].expr = Expr::BitwiseAnd(
                                    CloneExpr(*y_expr),
                                    Expr::BitwiseOr(std::move(y_plus_1), Expr::Constant(low_bits))
                                );
                            }
                        }
                        terms[i].expr.reset();
                        local_changed    = true;
                        strictly_reduced = true;
                        break;
                    }
                }

                // 2d. Exact half-subtractor / half-adder shift-difference identities
                //     (valid for all `a, b` at any `W >= 2`, comparison-free):
                //       `D_sub = ((a ^ b) >>u 1) - ((a - b) >>u 1)`
                //         - bits `0..W-2`: `~a & b`
                //         - bit `W-1`:     `~(a ^ b) & (a - b)`
                //       `D_add = ((a + b) >>u 1) - ((a ^ b) >>u 1)`
                //         - bits `0..W-2`: `a & b`
                //         - bit `W-1`:     `(a ^ b) & ~(a + b)`
                for (size_t i = 0; !rcr1_only && i < terms.size(); ++i) {
                    if (!terms[i].expr || terms[i].expr->kind != Expr::Kind::kShr
                        || terms[i].expr->constant_val != 1
                        || terms[i].expr->children.size() != 1)
                    {
                        continue;
                    }
                    const Expr &sum = *terms[i].expr->children[0];
                    if (SmallNodeCount(sum, 64) > 64 || HasComparison(sum)) { continue; }
                    auto two = MatchTwoTermSum(sum);
                    if (!two.has_value()) { continue; }

                    for (size_t j = 0; j < terms.size(); ++j) {
                        if (i == j || !terms[j].expr || terms[j].neg == terms[i].neg
                            || terms[j].expr->kind != Expr::Kind::kShr
                            || terms[j].expr->constant_val != 1
                            || terms[j].expr->children.size() != 1)
                        {
                            continue;
                        }
                        const Expr &xnode = *terms[j].expr->children[0];
                        if (xnode.kind != Expr::Kind::kXor || xnode.children.size() != 2) {
                            continue;
                        }
                        bool is_sub                 = false;
                        const Expr *a_expr          = nullptr;
                        const Expr *b_expr          = nullptr;
                        std::optional< uint64_t > b_const;

                        const bool direct_match =
                            (ExprStructurallyEqual(*xnode.children[0], *two->a)
                             && ExprStructurallyEqual(*xnode.children[1], *two->b))
                            || (ExprStructurallyEqual(*xnode.children[0], *two->b)
                                && ExprStructurallyEqual(*xnode.children[1], *two->a));
                        if (direct_match) {
                            is_sub = two->is_sub;
                            a_expr = two->a;
                            b_expr = two->b;
                        } else if (!two->is_sub) {
                            // Canonicalized constant subtraction: `sum = a + (-C)` paired with
                            // `xnode = a ^ C` (`C != 0`).
                            const Expr *sum_var   = nullptr;
                            uint64_t sum_const_v  = 0;
                            if (IsConstantSubtree(*two->b)) {
                                sum_var     = two->a;
                                sum_const_v = EvalConstantExpr(*two->b, bitwidth) & full;
                            } else if (IsConstantSubtree(*two->a)) {
                                sum_var     = two->b;
                                sum_const_v = EvalConstantExpr(*two->a, bitwidth) & full;
                            }
                            if (sum_var != nullptr) {
                                const Expr *xor_var  = nullptr;
                                uint64_t xor_const_v = 0;
                                if (IsConstantSubtree(*xnode.children[1])) {
                                    xor_var     = xnode.children[0].get();
                                    xor_const_v = EvalConstantExpr(*xnode.children[1], bitwidth) & full;
                                } else if (IsConstantSubtree(*xnode.children[0])) {
                                    xor_var     = xnode.children[1].get();
                                    xor_const_v = EvalConstantExpr(*xnode.children[0], bitwidth) & full;
                                }
                                if (xor_var != nullptr && xor_const_v != 0
                                    && ExprStructurallyEqual(*sum_var, *xor_var)
                                    && ModNeg(xor_const_v, bitwidth) == sum_const_v)
                                {
                                    is_sub  = true;
                                    a_expr  = sum_var;
                                    b_const = xor_const_v;
                                }
                            }
                        }
                        if (a_expr == nullptr) { continue; }

                        auto clone_b = [&]() -> std::unique_ptr< Expr > {
                            return b_const.has_value() ? Expr::Constant(*b_const)
                                                       : CloneExpr(*b_expr);
                        };
                        auto make_low_part = [&]() -> std::unique_ptr< Expr > {
                            return is_sub
                                ? Expr::BitwiseAnd(Expr::BitwiseNot(CloneExpr(*a_expr)), clone_b())
                                : Expr::BitwiseAnd(CloneExpr(*a_expr), clone_b());
                        };
                        auto make_msb_part = [&]() -> std::unique_ptr< Expr > {
                            return is_sub
                                ? Expr::BitwiseAnd(
                                      Expr::BitwiseNot(CloneExpr(xnode)), CloneExpr(sum)
                                  )
                                : Expr::BitwiseAnd(
                                      CloneExpr(xnode), Expr::BitwiseNot(CloneExpr(sum))
                                  );
                        };

                        // `D_sub = (xor >> 1) - (sub >> 1)` (`i` is neg, `j` is pos);
                        // `D_add = (add >> 1) - (xor >> 1)` (`i` is pos, `j` is neg).
                        const bool is_pos_d = is_sub ? terms[i].neg : !terms[i].neg;
                        size_t other_terms  = 0;
                        for (size_t k = 0; k < terms.size(); ++k) {
                            if (k != i && k != j && terms[k].expr) { ++other_terms; }
                        }

                        if ((demanded & msb) == 0) {
                            // Case A: bit `W - 1` undemanded — carries only flow upward,
                            // so `low_part` is exact for both `+D` and `-D` with any extra terms.
                            terms[i].expr    = make_low_part();
                            terms[i].neg     = !is_pos_d;
                            terms[j].expr.reset();
                            local_changed    = true;
                            strictly_reduced = true;
                            break;
                        }
                        if (demanded == msb && other_terms == 0 && is_pos_d) {
                            // Case B: only bit `W - 1` demanded on standalone `+D`.
                            // Must NOT fire for `-D` or `D + extra` because carries/borrows
                            // from bits `0..W-2` flip bit `W - 1`.
                            terms[i].expr    = make_msb_part();
                            terms[i].neg     = false;
                            terms[j].expr.reset();
                            local_changed    = true;
                            strictly_reduced = true;
                            break;
                        }
                        // Case C: full-width exact replacement (all `W` bits, both signs,
                        // any `other_terms`). Leave `strictly_reduced` unchanged so the
                        // orchestrator accepts only when downstream passes yield a net win.
                        const uint64_t low_bits = Bitmask(bitwidth - 1);
                        terms[i].expr = Expr::BitwiseOr(
                            Expr::BitwiseAnd(make_low_part(), Expr::Constant(low_bits)),
                            Expr::BitwiseAnd(make_msb_part(), Expr::Constant(msb))
                        );
                        terms[i].neg = !is_pos_d;
                        terms[j].expr.reset();
                        local_changed = true;
                        break;
                    }
                }

                // 2e. Exact complementary logical right-shift identities (universal for
                //     all `u`, all `1 <= k < W`, exact at all `W` bits):
                //       (i)  `lshr(u, k) + lshr(~u, k) == Bitmask(W - k)` (zero carries)
                //       (ii) `C - lshr(v, k) == lshr(~v, k) + (C - Bitmask(W - k))`
                //            when the folded constant vanishes on `carry_demand` or `~v`
                //            strictly simplifies `v` (e.g. `v = ~u` or `v = c - x`).
                auto are_bitwise_complements = [&](const Expr &a, const Expr &b) -> bool {
                    if (IsBitwiseNotOf(a, b, bitwidth) || IsBitwiseNotOf(b, a, bitwidth)) {
                        return true;
                    }
                    std::vector< LinearTerm > lin;
                    uint64_t c_sum = 0;
                    CollectLinearTerms(a, 1, bitwidth, lin, c_sum);
                    CollectLinearTerms(b, 1, bitwidth, lin, c_sum);
                    if (c_sum != full) { return false; }
                    std::vector< bool > used(lin.size(), false);
                    for (size_t li = 0; li < lin.size(); ++li) {
                        if (used[li]) { continue; }
                        uint64_t coeff_sum = lin[li].coeff;
                        used[li]           = true;
                        for (size_t lj = li + 1; lj < lin.size(); ++lj) {
                            if (!used[lj] && ExprStructurallyEqual(*lin[li].expr, *lin[lj].expr)) {
                                coeff_sum = ModAdd(coeff_sum, lin[lj].coeff, bitwidth);
                                used[lj]  = true;
                            }
                        }
                        if (coeff_sum != 0) { return false; }
                    }
                    return true;
                };
                auto try_simpler_complement = [&](const Expr &v) -> std::unique_ptr< Expr > {
                    if (v.kind == Expr::Kind::kNot && v.children.size() == 1) {
                        return CloneExpr(*v.children[0]);
                    }
                    std::vector< LinearTerm > lin;
                    uint64_t c_val = 0;
                    CollectLinearTerms(v, 1, bitwidth, lin, c_val);
                    if (lin.empty()) { return nullptr; }
                    // Group like terms and check if negating `v` strictly reduces
                    // negative-unit coefficients (e.g. `2 - x -> x - 3`).
                    struct GroupedTerm
                    {
                        uint64_t coeff;
                        const Expr *expr;
                    };
                    std::vector< GroupedTerm > grouped;
                    for (const auto &lt : lin) {
                        bool found = false;
                        for (auto &g : grouped) {
                            if (ExprStructurallyEqual(*g.expr, *lt.expr)) {
                                g.coeff = ModAdd(g.coeff, lt.coeff, bitwidth);
                                found   = true;
                                break;
                            }
                        }
                        if (!found) { grouped.push_back({ lt.coeff, lt.expr }); }
                    }
                    size_t pos_unit = 0;
                    size_t neg_unit = 0;
                    for (const auto &g : grouped) {
                        if (g.coeff == 1) { ++pos_unit; }
                        if (g.coeff == full) { ++neg_unit; }
                    }
                    if (neg_unit == 0 || neg_unit <= pos_unit) { return nullptr; }
                    std::unique_ptr< Expr > acc;
                    for (const auto &g : grouped) {
                        const uint64_t nc = ModNeg(g.coeff, bitwidth);
                        if (nc == 0) { continue; }
                        std::unique_ptr< Expr > piece;
                        if (nc == 1) {
                            piece = CloneExpr(*g.expr);
                        } else if (nc == full) {
                            piece = Expr::Negate(CloneExpr(*g.expr));
                        } else {
                            piece = Expr::Mul(Expr::Constant(nc), CloneExpr(*g.expr));
                        }
                        acc = acc ? Expr::Add(std::move(acc), std::move(piece)) : std::move(piece);
                    }
                    const uint64_t nc_const = (~c_val) & full;
                    if (nc_const != 0 || !acc) {
                        acc = acc ? Expr::Add(std::move(acc), Expr::Constant(nc_const))
                                  : Expr::Constant(nc_const);
                    }
                    return acc;
                };

                // 2e-i: Direct complementary shift pair `±(lshr(u, k) + lshr(~u, k))`.
                for (size_t i = 0; !rcr1_only && i < terms.size(); ++i) {
                    if (!terms[i].expr || terms[i].expr->kind != Expr::Kind::kShr
                        || terms[i].expr->children.size() != 1
                        || terms[i].expr->constant_val == 0
                        || terms[i].expr->constant_val >= bitwidth)
                    {
                        continue;
                    }
                    const uint64_t k = terms[i].expr->constant_val;
                    const Expr &u    = *terms[i].expr->children[0];
                    if (SmallNodeCount(u, 64) > 64) { continue; }
                    for (size_t j = i + 1; j < terms.size(); ++j) {
                        if (!terms[j].expr || terms[j].neg != terms[i].neg
                            || terms[j].expr->kind != Expr::Kind::kShr
                            || terms[j].expr->constant_val != k
                            || terms[j].expr->children.size() != 1)
                        {
                            continue;
                        }
                        const Expr &v = *terms[j].expr->children[0];
                        if (SmallNodeCount(v, 64) <= 64 && are_bitwise_complements(u, v)) {
                            const uint64_t sum_mask = Bitmask(bitwidth - static_cast< uint32_t >(k));
                            terms[i].expr           = Expr::Constant(sum_mask);
                            terms[j].expr.reset();
                            local_changed    = true;
                            strictly_reduced = true;
                            break;
                        }
                    }
                }

                // 2e-ii: Fold `C - lshr(v, k)` -> `lshr(~v, k) + (C - Bitmask(W - k))`.
                if (!rcr1_only) {
                    uint64_t const_sum = 0;
                    bool has_const     = false;
                    for (const auto &t : terms) {
                        if (t.expr && IsConstantSubtree(*t.expr)) {
                            const uint64_t cv = EvalConstantExpr(*t.expr, bitwidth) & full;
                            const_sum = t.neg ? ModSub(const_sum, cv, bitwidth)
                                              : ModAdd(const_sum, cv, bitwidth);
                            has_const = true;
                        }
                    }
                    if (has_const) {
                        for (size_t i = 0; i < terms.size(); ++i) {
                            if (!terms[i].expr || !terms[i].neg
                                || terms[i].expr->kind != Expr::Kind::kShr
                                || terms[i].expr->children.size() != 1
                                || terms[i].expr->constant_val == 0
                                || terms[i].expr->constant_val >= bitwidth)
                            {
                                continue;
                            }
                            const uint64_t k        = terms[i].expr->constant_val;
                            const uint64_t shift_m  = Bitmask(bitwidth - static_cast< uint32_t >(k));
                            const uint64_t new_c    = ModSub(const_sum, shift_m, bitwidth);
                            const bool const_drops  = (new_c & carry_demand) == 0;
                            const Expr &v           = *terms[i].expr->children[0];
                            auto simpler_comp       = SmallNodeCount(v, 64) <= 64
                                ? try_simpler_complement(v)
                                : nullptr;
                            if (!const_drops && !simpler_comp) { continue; }
                            auto comp_v = simpler_comp
                                ? std::move(simpler_comp)
                                : Expr::BitwiseNot(CloneExpr(v));
                            // Clear existing constant terms and insert `new_c` if needed.
                            for (auto &t : terms) {
                                if (t.expr && IsConstantSubtree(*t.expr)) { t.expr.reset(); }
                            }
                            terms[i].expr = Expr::LogicalShr(std::move(comp_v), k);
                            terms[i].neg  = false;
                            if (!const_drops) {
                                terms.push_back(
                                    SignedTerm{ .neg = false, .expr = Expr::Constant(new_c) }
                                );
                            }
                            local_changed    = true;
                            strictly_reduced = true;
                            break;
                        }
                    }
                }

                if (local_changed) {
                    changed = true;
                    auto rebuilt = RebuildAdditive(terms);
                    return RewriteShiftIdentitiesRec(
                        *rebuilt, demanded, bitwidth, changed, strictly_reduced, depth + 1,
                        rcr1_only
                    );
                }
            }

            // 3a. Exact low-bit rounding shift identity (all `y`, all `1 <= k < W`, exact
            //     even on wraparound):
            //     Let `M = 1 << (k - 1)`. If `rest` has `bit_{k-1}(rest) == bit_{k-1}(base)`:
            //       `((rest + (base & M)) >>u k) == ((rest + M) >>u k)`
            //       `((rest - (base & M)) >>u k) == (rest >>u k)`
            //     And if `bit_{k-1}(rest) == ~bit_{k-1}(base)`:
            //       `((rest + (base & M)) >>u k) == (rest >>u k)`
            //       `((rest - (base & M)) >>u k) == ((rest - M) >>u k)`
            if (!rcr1_only && expr.kind == Expr::Kind::kShr && expr.children.size() == 1
                && expr.constant_val >= 1 && expr.constant_val < bitwidth
                && expr.children[0]->kind == Expr::Kind::kAdd)
            {
                const auto k            = static_cast< uint32_t >(expr.constant_val);
                const uint64_t bit_m    = uint64_t{ 1 } << (k - 1);
                const uint64_t low_k    = Bitmask(k);
                const uint64_t low_km1  = k > 1 ? Bitmask(k - 1) : 0ULL;
                std::vector< SignedTerm > sum_terms;
                FlattenAdditive(*expr.children[0], false, sum_terms);
                for (size_t i = 0; i < sum_terms.size(); ++i) {
                    if (!sum_terms[i].expr || sum_terms[i].expr->kind != Expr::Kind::kAnd
                        || sum_terms[i].expr->children.size() != 2)
                    {
                        continue;
                    }
                    const Expr *masked_inner = nullptr;
                    if (IsConstantEqual(*sum_terms[i].expr->children[1], bit_m, bitwidth)) {
                        masked_inner = sum_terms[i].expr->children[0].get();
                    } else if (IsConstantEqual(*sum_terms[i].expr->children[0], bit_m, bitwidth)) {
                        masked_inner = sum_terms[i].expr->children[1].get();
                    }
                    if (masked_inner == nullptr) { continue; }
                    const Expr *base = masked_inner;
                    bool inner_flip  = false;
                    if (base->kind == Expr::Kind::kNot && base->children.size() == 1) {
                        base       = base->children[0].get();
                        inner_flip = true;
                    } else if (base->kind == Expr::Kind::kXor && base->children.size() == 2) {
                        if (IsConstantSubtree(*base->children[1])) {
                            inner_flip =
                                ((EvalConstantExpr(*base->children[1], bitwidth) & bit_m) != 0);
                            base = base->children[0].get();
                        } else if (IsConstantSubtree(*base->children[0])) {
                            inner_flip =
                                ((EvalConstantExpr(*base->children[0], bitwidth) & bit_m) != 0);
                            base = base->children[1].get();
                        }
                    }
                    // Verify `rest = sum - sum_terms[i]` equals `base + C_rem (mod 2^k)`
                    // with `(C_rem & Bitmask(k - 1)) == 0`.
                    std::vector< LinearTerm > rest_lin;
                    uint64_t rest_const = 0;
                    for (size_t j = 0; j < sum_terms.size(); ++j) {
                        if (j == i || !sum_terms[j].expr) { continue; }
                        CollectLinearTerms(
                            *sum_terms[j].expr, sum_terms[j].neg ? full : uint64_t{ 1 }, bitwidth,
                            rest_lin, rest_const
                        );
                    }
                    if ((rest_const & low_km1) != 0) { continue; }
                    uint64_t base_coeff = 0;
                    bool other_bad      = false;
                    for (const auto &lt : rest_lin) {
                        if (ExprStructurallyEqual(*lt.expr, *base)) {
                            base_coeff = (base_coeff + lt.coeff) & low_k;
                        } else if ((lt.coeff & low_k) != 0) {
                            other_bad = true;
                            break;
                        }
                    }
                    if (other_bad || base_coeff != 1) { continue; }
                    const bool rest_flipped = ((rest_const & bit_m) != 0) ^ inner_flip;
                    const bool is_neg       = sum_terms[i].neg;
                    uint64_t delta_c        = 0;
                    if (!is_neg && !rest_flipped) {
                        delta_c = bit_m;
                    } else if (is_neg && rest_flipped) {
                        delta_c = ModNeg(bit_m, bitwidth);
                    }
                    // Fold constants inside `sum_terms` cleanly so `(x + C) + 1` -> `x + (C + 1)`.
                    sum_terms[i].expr.reset();
                    if (delta_c != 0) {
                        bool folded_const = false;
                        for (auto &t : sum_terms) {
                            if (t.expr && IsConstantSubtree(*t.expr)) {
                                const uint64_t old_v = EvalConstantExpr(*t.expr, bitwidth) & full;
                                const uint64_t signed_v = t.neg ? ModNeg(old_v, bitwidth) : old_v;
                                const uint64_t new_v    = ModAdd(signed_v, delta_c, bitwidth);
                                t.neg                   = false;
                                if (new_v == 0) {
                                    t.expr.reset();
                                } else {
                                    t.expr = Expr::Constant(new_v);
                                }
                                folded_const = true;
                                break;
                            }
                        }
                        if (!folded_const) {
                            sum_terms.push_back(
                                SignedTerm{ .neg = false, .expr = Expr::Constant(delta_c) }
                            );
                        }
                    }
                    changed          = true;
                    strictly_reduced = true;
                    auto rebuilt_sum = RebuildAdditive(sum_terms);
                    const uint32_t out_w   = DemandedWidth(demanded, bitwidth);
                    const uint64_t sum_dem = (out_w + k >= bitwidth)
                        ? full
                        : Bitmask(out_w + k);
                    auto inner_rw = RewriteShiftIdentitiesRec(
                        *rebuilt_sum, sum_dem, bitwidth, changed, strictly_reduced, depth + 1,
                        rcr1_only
                    );
                    return Expr::LogicalShr(std::move(inner_rw), k);
                }
            }

            // 3b. Demanded-mask half-adder / half-subtractor expansion:
            //    when bit `W-1` is NOT demanded at `lshr(a ± b, 1)`, expand directly.
            if (!rcr1_only && expr.kind == Expr::Kind::kShr && expr.constant_val == 1
                && expr.children.size() == 1 && (demanded & msb) == 0
                && !HasComparison(*expr.children[0]))
            {
                if (auto two = MatchTwoTermSum(*expr.children[0]);
                    two.has_value() && SmallNodeCount(*expr.children[0], 64) <= 64)
                {
                    changed = true;
                    auto expanded = BuildHalfAdderExpanded(*two);
                    return RewriteShiftIdentitiesRec(
                        *expanded, demanded, bitwidth, changed, strictly_reduced, depth + 1,
                        rcr1_only
                    );
                }
            }

            // 4. Recurse into children with exact propagated demanded bitmasks.
            switch (expr.kind) {
                case Expr::Kind::kConstant:
                case Expr::Kind::kVariable:
                    return CloneExpr(expr);
                case Expr::Kind::kAnd: {
                    if (expr.children.size() == 2) {
                        uint64_t dl = demanded;
                        uint64_t dr = demanded;
                        if (IsConstantSubtree(*expr.children[1])) {
                            dl &= EvalConstantExpr(*expr.children[1], bitwidth) & full;
                        } else if (IsConstantSubtree(*expr.children[0])) {
                            dr &= EvalConstantExpr(*expr.children[0], bitwidth) & full;
                        }
                        return Expr::BitwiseAnd(
                            RewriteShiftIdentitiesRec(*expr.children[0], dl, bitwidth, changed, strictly_reduced, depth + 1, rcr1_only),
                            RewriteShiftIdentitiesRec(*expr.children[1], dr, bitwidth, changed, strictly_reduced, depth + 1, rcr1_only)
                        );
                    }
                    break;
                }
                case Expr::Kind::kOr: {
                    if (expr.children.size() == 2) {
                        uint64_t dl = demanded;
                        uint64_t dr = demanded;
                        if (IsConstantSubtree(*expr.children[1])) {
                            dl &= ~(EvalConstantExpr(*expr.children[1], bitwidth) & full);
                        } else if (IsConstantSubtree(*expr.children[0])) {
                            dr &= ~(EvalConstantExpr(*expr.children[0], bitwidth) & full);
                        }
                        return Expr::BitwiseOr(
                            RewriteShiftIdentitiesRec(*expr.children[0], dl, bitwidth, changed, strictly_reduced, depth + 1, rcr1_only),
                            RewriteShiftIdentitiesRec(*expr.children[1], dr, bitwidth, changed, strictly_reduced, depth + 1, rcr1_only)
                        );
                    }
                    break;
                }
                case Expr::Kind::kXor:
                    if (expr.children.size() == 2) {
                        return Expr::BitwiseXor(
                            RewriteShiftIdentitiesRec(*expr.children[0], demanded, bitwidth, changed, strictly_reduced, depth + 1, rcr1_only),
                            RewriteShiftIdentitiesRec(*expr.children[1], demanded, bitwidth, changed, strictly_reduced, depth + 1, rcr1_only)
                        );
                    }
                    break;
                case Expr::Kind::kNot:
                    if (expr.children.size() == 1) {
                        return Expr::BitwiseNot(
                            RewriteShiftIdentitiesRec(*expr.children[0], demanded, bitwidth, changed, strictly_reduced, depth + 1, rcr1_only)
                        );
                    }
                    break;
                case Expr::Kind::kAdd:
                    if (expr.children.size() == 2) {
                        return Expr::Add(
                            RewriteShiftIdentitiesRec(*expr.children[0], carry_demand, bitwidth, changed, strictly_reduced, depth + 1, rcr1_only),
                            RewriteShiftIdentitiesRec(*expr.children[1], carry_demand, bitwidth, changed, strictly_reduced, depth + 1, rcr1_only)
                        );
                    }
                    break;
                case Expr::Kind::kNeg:
                    if (expr.children.size() == 1) {
                        return Expr::Negate(
                            RewriteShiftIdentitiesRec(*expr.children[0], carry_demand, bitwidth, changed, strictly_reduced, depth + 1, rcr1_only)
                        );
                    }
                    break;
                case Expr::Kind::kMul: {
                    if (expr.children.size() == 2) {
                        uint64_t dl = carry_demand;
                        uint64_t dr = carry_demand;
                        auto mul_demand_for = [&](const Expr &c_expr) -> uint64_t {
                            const uint64_t cv = EvalConstantExpr(c_expr, bitwidth) & full;
                            if (cv == 0) { return 0; }
                            const uint32_t tz = static_cast< uint32_t >(std::countr_zero(cv));
                            return tz >= top_w ? 0ULL : Bitmask(top_w - tz);
                        };
                        if (IsConstantSubtree(*expr.children[1])) {
                            dl = mul_demand_for(*expr.children[1]);
                        } else if (IsConstantSubtree(*expr.children[0])) {
                            dr = mul_demand_for(*expr.children[0]);
                        }
                        return Expr::Mul(
                            RewriteShiftIdentitiesRec(*expr.children[0], dl, bitwidth, changed, strictly_reduced, depth + 1, rcr1_only),
                            RewriteShiftIdentitiesRec(*expr.children[1], dr, bitwidth, changed, strictly_reduced, depth + 1, rcr1_only)
                        );
                    }
                    break;
                }
                case Expr::Kind::kShr: {
                    if (expr.children.size() == 1) {
                        const uint64_t k = expr.constant_val;
                        const uint64_t child_d = k >= bitwidth ? 0ULL : ((demanded << k) & full);
                        return Expr::LogicalShr(
                            RewriteShiftIdentitiesRec(*expr.children[0], child_d, bitwidth, changed, strictly_reduced, depth + 1, rcr1_only),
                            k
                        );
                    }
                    break;
                }
                default:
                    break;
            }
            auto out = CloneNode(expr);
            for (const auto &c : expr.children) {
                out->children.push_back(RewriteShiftIdentitiesRec(*c, full, bitwidth, changed, strictly_reduced, depth + 1, rcr1_only));
            }
            return out;
        }

    } // namespace

    std::unique_ptr< Expr > RewriteShiftIdentities(
        const Expr &expr, uint64_t demanded_mask, uint32_t bitwidth, bool *strictly_reduced
    ) {
        if (strictly_reduced != nullptr) { *strictly_reduced = false; }
        if (bitwidth < 2 || bitwidth > 64 || !HasShiftOverArithmetic(expr)) { return nullptr; }
        bool changed = false;
        bool reduced = false;
        auto out     = RewriteShiftIdentitiesRec(expr, demanded_mask, bitwidth, changed, reduced, 0);
        if (!changed || !out || ExprStructurallyEqual(*out, expr)) { return nullptr; }
        if (strictly_reduced != nullptr) { *strictly_reduced = reduced; }
        return out;
    }

    std::unique_ptr< Expr > RewriteExactRcr1(const Expr &expr, uint32_t bitwidth) {
        if (bitwidth < 2 || bitwidth > 64 || !HasComparison(expr) || !HasShiftOverArithmetic(expr)) {
            return nullptr;
        }
        bool changed = false;
        bool reduced = false;
        auto out     = RewriteShiftIdentitiesRec(
            expr, Bitmask(bitwidth), bitwidth, changed, reduced, 0, /*rcr1_only=*/true
        );
        if (!changed || !out || ExprStructurallyEqual(*out, expr)) { return nullptr; }
        return out;
    }

} // namespace cobra
