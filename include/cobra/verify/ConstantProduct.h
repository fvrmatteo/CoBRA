#pragma once

// A product by a constant as Bitwuzla is best asked it.
//
// Bitwuzla bit-blasts `x * c` for a constant `c` as an adder per set bit of `c`, and a
// dense constant - `0x3FFFFFFFFFFFFFFE`, 61 bits set - makes a circuit no budget gets
// through: an identity Z3 proves in 0.06 s stays `unknown` after a minute, with or without
// the abstraction module, the preprocessing or the rewriting. The same product is the sum
// of shifts of `x` that the non-adjacent form of `c` names - `(x << 62) - (x << 1)` for
// that constant, and the identity is proved in 0.04 s. The value is the same modulo
// `2^width` for every `x`: only the circuit changes. It is written so when that form has
// fewer non-zero digits than `c` has set bits, and left a product otherwise.
//
// A question that multiplies one value by related constants - `c` and `-c`, or `c` and
// `c · 2^k` - is asked with those products built on one shared product instead
// (`SharedConstantProduct`, `ConstantProducts`); every other product keeps the form above.

#include <bitwuzla/cpp/bitwuzla.h>

#include <bit>
#include <cstdint>
#include <optional>
#include <unordered_map>
#include <utility>
#include <vector>

namespace cobra {

    // `x * c` at `width` bits (at most 64) as the signed sum of shifts of `x` the
    // non-adjacent form of `c` names, when it has fewer terms than `c` has set bits.
    inline std::optional< bitwuzla::Term > ConstantProduct(
        bitwuzla::TermManager &tm, const bitwuzla::Term &x, uint64_t c, uint32_t width
    ) {
        if (width == 0 || width > 64) {
            return std::nullopt;
        }
        const uint64_t mask = width == 64 ? ~uint64_t{ 0 } : ((uint64_t{ 1 } << width) - 1);
        c &= mask;
        // The digits of the non-adjacent form, low first: `k` odd takes the digit that
        // leaves `k - d` divisible by four. A digit at `width` or above is a multiple of
        // `2^width`, which is zero.
        std::vector< std::pair< uint32_t, int > > digits;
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
        if (digits.size() >= static_cast< size_t >(std::popcount(c))) {
            return std::nullopt;
        }
        const auto sort = tm.mk_bv_sort(width);
        std::optional< bitwuzla::Term > sum;
        for (const auto &[position, digit] : digits) {
            const bitwuzla::Term shifted = position == 0
                ? x
                : tm.mk_term(bitwuzla::Kind::BV_SHL, { x, tm.mk_bv_value_uint64(sort, position) });
            if (!sum) {
                sum = digit == 1 ? shifted : tm.mk_term(bitwuzla::Kind::BV_NEG, { shifted });
            } else {
                sum = tm.mk_term(digit == 1 ? bitwuzla::Kind::BV_ADD : bitwuzla::Kind::BV_SUB, { *sum, shifted });
            }
        }
        return sum.value_or(tm.mk_bv_zero(sort));
    }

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

    // `x * c` built on the product by its odd factor, `±((x * odd) << shift)`, the
    // product by `odd` written as `ConstantProduct` writes it. Bitwuzla shares
    // equal terms, so the products of `x` by `c`, `-c` and `c · 2^k` built this
    // way are one circuit and the shifts and negations around it. Built apart,
    // each is a circuit of its own, and an identity that needs them related - the
    // two sides of a zero test `(x·c - d) & (d - x·c)` - stays `unknown` past any
    // budget, where shared it is proved in milliseconds.
    inline bitwuzla::Term SharedConstantProduct(
        bitwuzla::TermManager &tm, const bitwuzla::Term &x, uint64_t c, uint32_t width
    ) {
        const auto sort   = tm.mk_bv_sort(width);
        const auto factor = FactorOf(c, width);
        if (!factor) {
            return tm.mk_bv_zero(sort);
        }
        bitwuzla::Term product = x;
        if (factor->odd != 1) {
            product = ConstantProduct(tm, x, factor->odd, width)
                          .value_or(tm.mk_term(
                              bitwuzla::Kind::BV_MUL, { x, tm.mk_bv_value_uint64(sort, factor->odd) }
                          ));
        }
        if (factor->shift != 0) {
            product = tm.mk_term(bitwuzla::Kind::BV_SHL, { product, tm.mk_bv_value_uint64(sort, factor->shift) });
        }
        return factor->negated ? tm.mk_term(bitwuzla::Kind::BV_NEG, { product }) : product;
    }

    // The products of one question, for a translation that sees the whole
    // question only once it has built it. The first build notes every product by
    // a constant and its operand (`Note`) and writes each the way it always is;
    // when some operand turned out to be multiplied by related constants
    // (`Related`), the question is built once more after `Share`, and those
    // products - only those - are `SharedConstantProduct`s (`Shared`). A question
    // with no related products is built exactly as it was without this.
    class ConstantProducts
    {
      public:
        void Note(const bitwuzla::Term &x, uint64_t c, uint32_t width) {
            if (!sharing_) {
                noted_[x].emplace_back(c, width);
            }
        }

        bool Related() const {
            for (const auto &[x, products] : noted_) {
                for (size_t i = 0; i < products.size(); ++i) {
                    for (size_t j = i + 1; j < products.size(); ++j) {
                        if (products[i].second == products[j].second
                            && RelatedFactors(products[i].first, products[j].first, products[i].second))
                        {
                            return true;
                        }
                    }
                }
            }
            return false;
        }

        void Share() { sharing_ = true; }

        // Whether `x * c` is built on the shared product: after `Share`, and with
        // `x` noted multiplied by a constant related to `c`.
        bool Shared(const bitwuzla::Term &x, uint64_t c, uint32_t width) const {
            if (!sharing_) {
                return false;
            }
            const auto found = noted_.find(x);
            if (found == noted_.end()) {
                return false;
            }
            for (const auto &[other, other_width] : found->second) {
                if (other_width == width && RelatedFactors(c, other, width)) {
                    return true;
                }
            }
            return false;
        }

      private:
        bool sharing_ = false;
        std::unordered_map< bitwuzla::Term, std::vector< std::pair< uint64_t, uint32_t > > > noted_;
    };

} // namespace cobra
