#pragma once

// Right shifts under a demanded mask.
//
// A right shift over a sum, `(a + b) >> s`, is where the semilinear reading
// of an expression ends: the bits shifted in carry into every lower position,
// so no sum of bitwise atoms reproduces it. But `2^s * (L >> s)` is
// `L - (L mod 2^s)` exactly, in every ring, so scaling the whole expression
// by `2^s` turns each such shift into its operand less a remainder - and the
// remainder of a sum by two is its parity, a bitwise atom. The scaled
// expression is semilinear where the original was not. Its simplified form
// divided back by `2^s` agrees with the original on every bit below the top
// `s`, which is all a caller reading only the low bits ever asked for.

#include "cobra/core/Expr.h"

#include <cstdint>
#include <memory>
#include <optional>

namespace cobra {

    // A bitwise function of variables and constants, a right shift over one
    // included: what the semilinear normalizer takes as an atom.
    bool IsBitwiseAtom(const Expr &expr);

    // True when some right shift in `expr` reads an operand that is not a
    // bitwise atom.
    bool HasShiftOverArithmetic(const Expr &expr);

    // One past the highest bit a demanded mask asks for, or zero when it asks
    // for nothing.
    uint32_t DemandedWidth(uint64_t mask, uint32_t bitwidth);

    struct LiftedShifts
    {
        // Equal to `2^shift * expr` in the ring, with every shift by `shift`
        // or less - over a sum or over an atom - turned into a sum. A shift by
        // more, or one under a bitwise operator, stays the atom it is.
        std::unique_ptr< Expr > scaled;

        // The largest amount lifted. `scaled / 2^shift` agrees with `expr`
        // below the top `shift` bits only.
        uint32_t shift = 0;
    };

    // Scales `expr` by the largest shift it takes over arithmetic and lifts
    // every shift within that amount out. Declines when there is no shift over
    // arithmetic, when one sits over another, or when a sum is shifted by more
    // than one, its remainder being no bitwise atom.
    std::optional< LiftedShifts > LiftShifts(const Expr &expr, uint32_t bitwidth);

    // `expr / 2^shift` when every term carries the factor structurally -
    // constants and coefficients divisible by `2^shift`, under sums and
    // negations. Null otherwise.
    //
    // `exact_width` is how many low bits of `expr` are meant, when fewer than
    // `bitwidth`: an answer found in that narrower ring spells `-2` as
    // `2^exact_width - 2`, which divides to the large coefficient
    // `2^(exact_width - 1) - 1` rather than to `-1`. Read as signed at that
    // width, which changes nothing below it, it divides to `-1`. The quotient
    // is then right on the low `exact_width - shift` bits.
    std::unique_ptr< Expr > DivideByPowerOfTwo(
        const Expr &expr, uint32_t shift, uint32_t bitwidth, uint32_t exact_width = 0
    );

    // Rewrites exact algebraic shift-over-arithmetic identities under a demanded
    // bitmask:
    //  1. Overflow-carry half-adder / half-subtractor (`RCR 1`) cancellation:
    //     `lshr(a + b, 1) {+,|,^} select(a + b <u a, 2^(W-1), 0) == (a & b) + lshr(a ^ b, 1)`
    //     `lshr(a - b, 1) {+,|,^} select(a <u b, 2^(W-1), 0) == lshr(a ^ b, 1) - (~a & b)`
    //  2. Demanded-mask half-adder / half-subtractor expansion when bit `W-1` is
    //     undemanded at the shift site (under root demand, `& M`, or `<< s`).
    //  3. Carry-rounding merge: `(((x << s) & (M << s)) + (c << s)) >> (s + k) + (x >> k)`
    //     -> `(x + c) >> k` (and two-variable `((x & M) + (y & M)) >> k + (x >> k) + (y >> k)`
    //     -> `(x + y) >> k`) whenever the top `k` bits are undemanded at the sum site.
    // Returns nullptr if no rewrite applies. When `strictly_reduced` is non-null,
    // sets it to true iff a strict reduction rule (carry-rounding shift merge)
    // fired, as opposed to an intermediate half-adder expansion that requires
    // downstream algebraic cancellation.
    std::unique_ptr< Expr > RewriteShiftIdentities(
        const Expr &expr, uint64_t demanded_mask, uint32_t bitwidth,
        bool *strictly_reduced = nullptr
    );

    // Rewrites ONLY exact, unconditionally equivalent RCR-1 half-adder /
    // half-subtractor carry-select subexpressions into their comparison-free
    // bitvector forms (`(a & b) + lshr(a ^ b, 1)`, `lshr(a ^ b, 1) - (~a & b)`,
    // `(a | b) - lshr(a ^ b, 1)`). Safe to apply prior to algebraic/SMT
    // equivalence verification because every rewritten subexpression is
    // bit-for-bit identical on all inputs at `bitwidth`.
    // Returns nullptr if no RCR-1 subexpression is present.
    std::unique_ptr< Expr > RewriteExactRcr1(const Expr &expr, uint32_t bitwidth);

} // namespace cobra
