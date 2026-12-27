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
//
// Which of these a question gets is `Z3VerificationSettings::constant_products`
// (`EncodeConstantProduct`): the solver's multiplier for every product (kPlain), the
// non-adjacent form (kDense), or that and the shared product (kRelated, the default).

#include "cobra/verify/ProductFactor.h"
#include "cobra/verify/Z3Verifier.h"

#include <bitwuzla/cpp/bitwuzla.h>

#include <algorithm>
#include <bit>
#include <cstdint>
#include <optional>
#include <unordered_map>
#include <utility>
#include <vector>

namespace cobra {

    // Build `x << shift` at `width` bits using `BV_CONCAT`/`BV_EXTRACT` when `0 < shift < width`
    // so constant shifts stay zero-cost bit-wiring in Bitwuzla.
    inline bitwuzla::Term ConstShiftLeft(
        bitwuzla::TermManager &tm, const bitwuzla::Term &x, uint32_t shift, uint32_t width
    ) {
        if (shift == 0) {
            return x;
        }
        if (shift >= width) {
            return tm.mk_bv_zero(tm.mk_bv_sort(width));
        }
        const auto high = tm.mk_term(bitwuzla::Kind::BV_EXTRACT, { x }, { width - shift - 1, 0 });
        const auto low  = tm.mk_bv_zero(tm.mk_bv_sort(shift));
        return tm.mk_term(bitwuzla::Kind::BV_CONCAT, { high, low });
    }

    // Balanced binary adder tree over signed NAF terms `sum_i digit_i * (x << pos_i)`.
    inline bitwuzla::Term BalancedNafSum(
        bitwuzla::TermManager &tm, const bitwuzla::Term &x,
        const std::vector< std::pair< uint32_t, int > > &digits, uint32_t width
    ) {
        const auto sort = tm.mk_bv_sort(width);
        if (digits.empty()) {
            return tm.mk_bv_zero(sort);
        }
        std::vector< bitwuzla::Term > terms;
        terms.reserve(digits.size());
        for (const auto &[position, digit] : digits) {
            bitwuzla::Term t = ConstShiftLeft(tm, x, position, width);
            if (digit < 0) {
                t = tm.mk_term(bitwuzla::Kind::BV_NEG, { t });
            }
            terms.push_back(std::move(t));
        }
        while (terms.size() > 1) {
            std::vector< bitwuzla::Term > next;
            next.reserve((terms.size() + 1) / 2);
            for (size_t i = 0; i < terms.size(); i += 2) {
                if (i + 1 < terms.size()) {
                    next.push_back(tm.mk_term(bitwuzla::Kind::BV_ADD, { terms[i], terms[i + 1] }));
                } else {
                    next.push_back(std::move(terms[i]));
                }
            }
            terms = std::move(next);
        }
        return terms.front();
    }

    // `x * c` at `width` bits (at most 64) as a balanced signed sum of shifts of `x`
    // only when the NAF is genuinely sparse (`<= 6` terms or `<= popcount(c)/3`);
    // dense random odd multipliers stay `BV_MUL` so Bitwuzla's carry-save multiplier
    // and rewriter are not degraded into a 20-deep shift/add chain.
    inline std::optional< bitwuzla::Term > ConstantProduct(
        bitwuzla::TermManager &tm, const bitwuzla::Term &x, uint64_t c, uint32_t width
    ) {
        if (width == 0 || width > 64) {
            return std::nullopt;
        }
        c &= ProductMask(width);
        const auto digits = NafDigits(c, width);
        const auto ones   = static_cast< size_t >(std::popcount(c));
        if (digits.size() >= ones || (digits.size() > 6 && digits.size() * 3 > ones)) {
            return std::nullopt;
        }
        return BalancedNafSum(tm, x, digits, width);
    }

    // `x * c` built on the product by its odd factor, `±((x * odd) << shift)`, the
    // product by `odd` written as `ConstantProduct` writes it.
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
            product = ConstShiftLeft(tm, product, factor->shift, width);
        }
        return factor->negated ? tm.mk_term(bitwuzla::Kind::BV_NEG, { product }) : product;
    }

    // Build `x * c` from an explicit shared odd base `odd_base` via `SharedProductRelation`.
    inline std::optional< bitwuzla::Term > SharedConstantProductFromBase(
        bitwuzla::TermManager &tm, const bitwuzla::Term &x, uint64_t c, uint32_t width, uint64_t odd_base
    ) {
        const auto rel = FindSharedProductRelation(odd_base, c, width);
        if (rel.kind == SharedProductRelation::Kind::kNone) {
            return std::nullopt;
        }
        const auto sort        = tm.mk_bv_sort(width);
        bitwuzla::Term y = odd_base == 1
            ? x
            : ConstantProduct(tm, x, odd_base, width)
                  .value_or(tm.mk_term(bitwuzla::Kind::BV_MUL, { x, tm.mk_bv_value_uint64(sort, odd_base) }));
        if (rel.kind == SharedProductRelation::Kind::kModularRatio) {
            return BalancedNafSum(tm, y, NafDigits(rel.ratio, width), width);
        }
        bitwuzla::Term base_term = ConstShiftLeft(tm, y, rel.shift, width);
        if (rel.negated) {
            base_term = tm.mk_term(bitwuzla::Kind::BV_NEG, { base_term });
        }
        if (rel.delta == 0) {
            return base_term;
        }
        return tm.mk_term(
            bitwuzla::Kind::BV_ADD, { base_term, BalancedNafSum(tm, x, NafDigits(rel.delta, width), width) }
        );
    }

    // `x * c` at `width` bits as `encoding` writes it, or nothing where that is the
    // solver's own multiplier. `related` says whether the question also multiplies `x`
    // by a constant related to `c`; only kRelated reads it.
    inline std::optional< bitwuzla::Term > EncodeConstantProduct(
        bitwuzla::TermManager &tm, const bitwuzla::Term &x, uint64_t c, uint32_t width,
        ConstantProductEncoding encoding, bool related
    ) {
        if (width == 0 || width > 64 || encoding == ConstantProductEncoding::kPlain) {
            return std::nullopt;
        }
        if (encoding == ConstantProductEncoding::kRelated && related) {
            return SharedConstantProduct(tm, x, c, width);
        }
        return ConstantProduct(tm, x, c, width);
    }

    // The products of one question, for a translation that sees the whole
    // question only once it has built it. Supports same-odd-factor, modular-ratio,
    // and affine-sparse product sharing under one canonical base per `(x, width)`.
    class ConstantProducts
    {
      public:
        void Note(const bitwuzla::Term &x, uint64_t c, uint32_t width) {
            if (!sharing_ && width > 0 && width <= 64) {
                noted_[x].emplace_back(c & ProductMask(width), width);
            }
        }

        bool Related() const {
            for (const auto &[x, products] : noted_) {
                for (size_t i = 0; i < products.size(); ++i) {
                    for (size_t j = i + 1; j < products.size(); ++j) {
                        if (products[i].second == products[j].second
                            && RelatedBySharedProduct(products[i].first, products[j].first, products[i].second))
                        {
                            return true;
                        }
                    }
                }
            }
            return false;
        }

        void Share() {
            sharing_ = true;
            bases_.clear();
            for (const auto &[x, products] : noted_) {
                // Group noted constants by width and choose the odd base that covers the most
                // distinct constants via modular-ratio / affine-sparse relations.
                std::unordered_map< uint32_t, std::vector< uint64_t > > by_width;
                for (const auto &[c, w] : products) {
                    auto &vec = by_width[w];
                    if (c != 0 && std::find(vec.begin(), vec.end(), c) == vec.end()) {
                        vec.push_back(c);
                    }
                }
                for (const auto &[w, consts] : by_width) {
                    if (consts.size() < 2) {
                        continue;
                    }
                    uint64_t best_base       = 0;
                    size_t best_covered      = 0;
                    size_t best_total_cost   = SIZE_MAX;
                    size_t best_mod_ratios   = 0;
                    for (const uint64_t c : consts) {
                        const auto f = FactorOf(c, w);
                        if (!f || f->odd <= 1) {
                            continue;
                        }
                        size_t covered    = 0;
                        size_t total_cost = 0;
                        size_t mod_ratios = 0;
                        for (const uint64_t other : consts) {
                            const auto rel = FindSharedProductRelation(f->odd, other, w);
                            if (rel.kind != SharedProductRelation::Kind::kNone) {
                                ++covered;
                                total_cost += rel.cost;
                                if (rel.kind == SharedProductRelation::Kind::kModularRatio) {
                                    ++mod_ratios;
                                }
                            }
                        }
                        const bool better = covered >= 2
                            && (covered > best_covered
                                || (covered == best_covered
                                    && (total_cost < best_total_cost
                                        || (total_cost == best_total_cost
                                            && (mod_ratios > best_mod_ratios
                                                || (mod_ratios == best_mod_ratios
                                                    && f->odd < best_base))))));
                        if (better) {
                            best_covered    = covered;
                            best_total_cost = total_cost;
                            best_mod_ratios = mod_ratios;
                            best_base       = f->odd;
                        }
                    }
                    if (best_base != 0) {
                        bases_[x][w] = best_base;
                    }
                }
            }
        }

        // Whether `x * c` is built on the shared product: after `Share`, and with
        // `x` noted multiplied by a constant related to `c`.
        bool Shared(const bitwuzla::Term &x, uint64_t c, uint32_t width) const {
            if (!sharing_ || width == 0 || width > 64) {
                return false;
            }
            c &= ProductMask(width);
            if (const auto base = BaseFor(x, width)) {
                if (FindSharedProductRelation(*base, c, width).kind != SharedProductRelation::Kind::kNone) {
                    return true;
                }
            }
            const auto found = noted_.find(x);
            if (found == noted_.end()) {
                return false;
            }
            for (const auto &[other, other_width] : found->second) {
                if (other_width == width && RelatedBySharedProduct(c, other, width)) {
                    return true;
                }
            }
            return false;
        }

        // Encode `x * c` using the shared base for `(x, width)` when available,
        // falling back to `EncodeConstantProduct`.
        std::optional< bitwuzla::Term > Encode(
            bitwuzla::TermManager &tm, const bitwuzla::Term &x, uint64_t c, uint32_t width,
            ConstantProductEncoding encoding
        ) const {
            if (width == 0 || width > 64 || encoding == ConstantProductEncoding::kPlain) {
                return std::nullopt;
            }
            c &= ProductMask(width);
            if (sharing_ && encoding == ConstantProductEncoding::kRelated) {
                if (const auto base = BaseFor(x, width)) {
                    if (auto shared = SharedConstantProductFromBase(tm, x, c, width, *base)) {
                        return shared;
                    }
                }
            }
            return EncodeConstantProduct(tm, x, c, width, encoding, Shared(x, c, width));
        }

      private:
        std::optional< uint64_t > BaseFor(const bitwuzla::Term &x, uint32_t width) const {
            const auto it = bases_.find(x);
            if (it == bases_.end()) {
                return std::nullopt;
            }
            const auto wit = it->second.find(width);
            return wit == it->second.end() ? std::nullopt : std::optional< uint64_t >(wit->second);
        }

        bool sharing_ = false;
        std::unordered_map< bitwuzla::Term, std::vector< std::pair< uint64_t, uint32_t > > > noted_;
        std::unordered_map< bitwuzla::Term, std::unordered_map< uint32_t, uint64_t > > bases_;
    };

} // namespace cobra
