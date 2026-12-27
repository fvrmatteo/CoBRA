#include "cobra/core/RingProof.h"

#include "cobra/core/BitWidth.h"
#include "cobra/core/Expr.h"

#include <algorithm>
#include <bit>
#include <map>
#include <numeric>
#include <optional>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace cobra {

    namespace {

        // A product of atoms, by id, sorted; an atom appears once per power.
        using Monomial = std::vector< uint32_t >;
        // Monomial -> coefficient, every coefficient non-zero and reduced
        // modulo 2^bitwidth. Ordered, so that two equal polynomials compare
        // and print equal.
        using Poly = std::map< Monomial, uint64_t >;

        // An indeterminate of the ring: a variable, or an operation the ring
        // cannot see into, over operands already in normal form.
        struct Atom
        {
            Expr::Kind kind     = Expr::Kind::kVariable;
            uint32_t variable   = 0;
            // The folded constant operand of `&`, `|` and `^`; the amount of a
            // shift.
            uint64_t constant   = 0;
            std::vector< Poly > operands;
        };

        class Normalizer
        {
          public:
            Normalizer(uint32_t bitwidth, const RingProofLimits &limits, bool expand_mba = false,
                       uint32_t residue_bits = 0,
                       const std::unordered_map< uint32_t, uint64_t > *residue_values = nullptr)
                : bitwidth_(bitwidth),
                  mask_(Bitmask(bitwidth)),
                  limits_(limits),
                  expand_mba_(expand_mba),
                  residue_bits_(residue_bits),
                  residue_mask_(residue_bits == 0 ? 0 : Bitmask(residue_bits)),
                  residue_values_(residue_values) {}

            // The normal form of `expr`, with each comparison in `cases` read as
            // the constant it maps to, and any other one as an atom. Nothing
            // when a limit was reached.
            Poly Run(const Expr &expr, const std::unordered_map< const Expr *, uint64_t > &cases,
                     bool *ok) {
                cases_  = &cases;
                failed_ = false;
                Poly result = Normalize(expr);
                if (!failed_ && expand_mba_) {
                    ReduceHalvingCarry(result);
                    ReduceUnitOffsetShr(result);
                    ReduceScaledShifts(result);
                }
                if (ok != nullptr) {
                    *ok = !failed_;
                }
                return result;
            }

            std::optional< Poly >
            Run(const Expr &expr, const std::unordered_map< const Expr *, uint64_t > &cases) {
                bool ok = false;
                Poly result = Run(expr, cases, &ok);
                if (!ok) {
                    return std::nullopt;
                }
                return result;
            }

            struct ComparisonInfo
            {
                Expr::Kind kind = Expr::Kind::kCmpEq;
                std::string lhs_key;
                std::string rhs_key;
                std::optional< uint64_t > lhs_const;
                std::optional< uint64_t > rhs_const;
            };

            std::optional< ComparisonInfo > AnalyzeComparison(const Expr &comparison) {
                if (!IsComparison(comparison.kind) || comparison.children.size() != 2) {
                    return std::nullopt;
                }
                static const std::unordered_map< const Expr *, uint64_t > kNoCases;
                const auto lform = Run(*comparison.children[0], kNoCases);
                const auto rform = Run(*comparison.children[1], kNoCases);
                if (!lform || !rform) {
                    return std::nullopt;
                }
                ComparisonInfo info;
                info.kind      = comparison.kind;
                info.lhs_key   = Serialize(*lform);
                info.rhs_key   = Serialize(*rform);
                info.lhs_const = ConstantOf(*lform);
                info.rhs_const = ConstantOf(*rform);
                return info;
            }

            // What the proof splits a comparison by: its normal form, with
            // every comparison read as the atom it is. Two comparisons whose
            // operands normalise alike are the same function and take the same
            // value in every case; one that folds to a constant takes no case
            // at all, and is none (nothing).
            std::optional< std::string > ComparisonKey(const Expr &comparison) {
                static const std::unordered_map< const Expr *, uint64_t > kNoCases;
                const auto form = Run(comparison, kNoCases);
                if (!form || ConstantOf(*form)) {
                    return std::nullopt;
                }
                return Serialize(*form);
            }

            // Merges same-coefficient disjoint constant-mask terms over the same base `X`:
            //   `c * (X & M1) + c * (X & M2) == c * (X & (M1 | M2))` whenever `(M1 & M2) == 0`
            //   (collapsing to `c * X` when `M1 | M2 == mask_`).
            void MergeDisjointMasks(Poly &poly) {
                if (!expand_mba_ || failed_ || poly.size() < 2) {
                    return;
                }
                struct MaskedEntry
                {
                    uint32_t atom_id = 0;
                    uint64_t mask    = 0;
                    uint64_t coeff   = 0;
                };
                std::unordered_map< std::string, std::vector< MaskedEntry > > groups;
                for (const auto &[monomial, coeff] : poly) {
                    if (monomial.size() != 1) {
                        continue;
                    }
                    const uint32_t id = monomial[0];
                    const Atom &a     = atoms_[id];
                    if (a.kind == Expr::Kind::kAnd && a.operands.size() == 1 && a.constant != mask_) {
                        groups[Serialize(a.operands[0])].push_back({ id, a.constant & mask_, coeff });
                    }
                }
                for (auto &[base_key, entries] : groups) {
                    if (entries.size() < 2) {
                        continue;
                    }
                    // Group by identical coefficient and check for pairwise-disjoint masks.
                    for (size_t i = 0; i < entries.size(); ++i) {
                        if (entries[i].mask == 0) {
                            continue;
                        }
                        uint64_t merged_mask = entries[i].mask;
                        std::vector< size_t > bucket{ i };
                        for (size_t j = i + 1; j < entries.size(); ++j) {
                            if (entries[j].mask != 0 && entries[j].coeff == entries[i].coeff
                                && (merged_mask & entries[j].mask) == 0)
                            {
                                merged_mask |= entries[j].mask;
                                bucket.push_back(j);
                            }
                        }
                        if (bucket.size() < 2) {
                            continue;
                        }
                        const uint64_t coeff = entries[i].coeff;
                        const Poly base      = atoms_[entries[i].atom_id].operands[0];
                        for (const size_t idx : bucket) {
                            poly.erase(Monomial{ entries[idx].atom_id });
                            entries[idx].mask = 0;
                        }
                        Poly combined = merged_mask == mask_
                            ? base
                            : AndOr(Expr::Kind::kAnd, { base, Constant(merged_mask) }, false);
                        if (failed_) {
                            return;
                        }
                        AddInto(poly, coeff == 1 ? combined : Multiply(Constant(coeff), combined));
                        if (poly.size() > limits_.max_terms) {
                            failed_ = true;
                            return;
                        }
                    }
                }
            }

            // Exposes scaled-shift & scaled-and reduction for `PolysAgreeMod2W(lhs - rhs)`.
            // Returns false if any limit was exceeded while reducing.
            bool ReduceDiff(Poly &diff) {
                failed_ = false;
                MergeDisjointMasks(diff);
                ReduceHalvingCarry(diff);
                ReduceScaledShifts(diff);
                ReduceScaledAnds(diff);
                if (failed_) {
                    return false;
                }
                ReduceDisjointMaskSums(diff);
                return !failed_;
            }

            // Cancels linear combinations of constant-masked atoms `sum_i c_i * (X & M_i)`
            // sharing the same base `X` (including unmasked `X = X & mask_`) by partitioning
            // `mask_` into disjoint atomic mask pieces `A_j` and checking whether every piece's
            // net coefficient vanishes modulo `2^bitwidth_`.
            void ReduceDisjointMaskSums(Poly &diff) const {
                if (diff.size() < 2) {
                    return;
                }
                struct Entry {
                    uint32_t atom_id = 0;
                    uint64_t mask    = 0;
                    uint64_t coeff   = 0;
                };
                std::unordered_map< std::string, std::vector< Entry > > groups;
                for (const auto &[monomial, coeff] : diff) {
                    if (monomial.size() != 1) {
                        continue;
                    }
                    const uint32_t id = monomial[0];
                    const Atom &a     = atoms_[id];
                    if (a.kind == Expr::Kind::kAnd && a.operands.size() == 1 && a.constant != mask_) {
                        groups[Serialize(a.operands[0])].push_back({ id, a.constant & mask_, coeff });
                    } else {
                        groups[Serialize(AtomPoly(id))].push_back({ id, mask_, coeff });
                    }
                }
                for (const auto &[base_key, entries] : groups) {
                    if (entries.size() < 2) {
                        continue;
                    }
                    bool any_masked = false;
                    for (const auto &e : entries) {
                        if (e.mask != mask_) {
                            any_masked = true;
                            break;
                        }
                    }
                    if (!any_masked) {
                        continue;
                    }
                    std::vector< uint64_t > pieces{ mask_ };
                    for (const auto &e : entries) {
                        if (e.mask == mask_ || e.mask == 0) {
                            continue;
                        }
                        std::vector< uint64_t > next;
                        next.reserve(pieces.size() * 2);
                        for (const uint64_t p : pieces) {
                            const uint64_t lo = p & e.mask;
                            const uint64_t hi = p & (~e.mask & mask_);
                            if (lo != 0) {
                                next.push_back(lo);
                            }
                            if (hi != 0) {
                                next.push_back(hi);
                            }
                        }
                        pieces = std::move(next);
                        if (pieces.size() > 64) {
                            break;
                        }
                    }
                    if (pieces.size() > 64) {
                        continue;
                    }
                    bool all_zero = true;
                    for (const uint64_t p : pieces) {
                        uint64_t sum = 0;
                        for (const auto &e : entries) {
                            if ((e.mask & p) != 0) {
                                sum = ModAdd(sum, e.coeff, bitwidth_);
                            }
                        }
                        if (sum != 0) {
                            all_zero = false;
                            break;
                        }
                    }
                    if (all_zero) {
                        for (const auto &e : entries) {
                            diff.erase(Monomial{ e.atom_id });
                        }
                    }
                }
            }

          private:
            Poly Constant(uint64_t value) const {
                value &= mask_;
                Poly result;
                if (value != 0) {
                    result.emplace(Monomial{}, value);
                }
                return result;
            }

            static std::optional< uint64_t > ConstantOf(const Poly &poly) {
                if (poly.empty()) {
                    return 0;
                }
                if (poly.size() == 1 && poly.begin()->first.empty()) {
                    return poly.begin()->second;
                }
                return std::nullopt;
            }

            void AddInto(Poly &into, const Poly &term, bool negate = false) const {
                for (const auto &[monomial, coefficient] : term) {
                    const uint64_t value = negate ? ModNeg(coefficient, bitwidth_) : coefficient;
                    auto [slot, inserted] = into.try_emplace(monomial, value);
                    if (!inserted) {
                        slot->second = ModAdd(slot->second, value, bitwidth_);
                        if (slot->second == 0) {
                            into.erase(slot);
                        }
                    }
                }
            }

            Poly Negate(const Poly &poly) const {
                Poly result;
                AddInto(result, poly, /*negate=*/true);
                return result;
            }

            // `~poly`, which is `-1 - poly`.
            Poly Complement(const Poly &poly) const {
                Poly result = Constant(mask_);
                AddInto(result, poly, /*negate=*/true);
                return result;
            }

            Poly Multiply(const Poly &lhs, const Poly &rhs) {
                Poly result;
                if (lhs.size() * rhs.size() > limits_.max_terms * 16) {
                    failed_ = true;
                    return result;
                }
                for (const auto &[left, a] : lhs) {
                    for (const auto &[right, b] : rhs) {
                        const uint64_t coefficient = ModMul(a, b, bitwidth_);
                        if (coefficient == 0) {
                            continue;
                        }
                        Monomial product;
                        product.reserve(left.size() + right.size());
                        std::merge(
                            left.begin(), left.end(), right.begin(), right.end(),
                            std::back_inserter(product)
                        );
                        auto [slot, inserted] = result.try_emplace(std::move(product), coefficient);
                        if (!inserted) {
                            slot->second = ModAdd(slot->second, coefficient, bitwidth_);
                            if (slot->second == 0) {
                                result.erase(slot);
                            }
                        }
                    }
                }
                if (result.size() > limits_.max_terms) {
                    failed_ = true;
                }
                return result;
            }

            static std::string Serialize(const Poly &poly) {
                std::string out;
                for (const auto &[monomial, coefficient] : poly) {
                    out += std::to_string(coefficient);
                    out += ':';
                    for (const uint32_t atom : monomial) {
                        out += std::to_string(atom);
                        out += ',';
                    }
                    out += ';';
                }
                return out;
            }

            Poly AtomPoly(uint32_t id) const {
                Poly result;
                result.emplace(Monomial{ id }, 1);
                return result;
            }

            // The atom `poly` is, when it is exactly one atom of kind `kind`.
            std::optional< uint32_t > SingleAtom(const Poly &poly, Expr::Kind kind) const {
                if (poly.size() != 1) {
                    return std::nullopt;
                }
                const auto &[monomial, coefficient] = *poly.begin();
                if (coefficient != 1 || monomial.size() != 1 || atoms_[monomial[0]].kind != kind) {
                    return std::nullopt;
                }
                return monomial[0];
            }

            // The atom with these parts, made once: the same parts always name
            // the same id, which is what makes equal normal forms comparable.
            Poly Intern(Expr::Kind kind, uint64_t constant, std::vector< Poly > operands, uint32_t variable = 0) {
                std::string key = std::to_string(static_cast< int >(kind));
                key += '/';
                key += std::to_string(variable);
                key += '/';
                key += std::to_string(constant);
                for (const auto &operand : operands) {
                    key += '[';
                    key += Serialize(operand);
                    key += ']';
                }
                auto [slot, inserted] = ids_.try_emplace(std::move(key), static_cast< uint32_t >(atoms_.size()));
                if (inserted) {
                    atoms_.push_back(Atom{ .kind = kind, .variable = variable, .constant = constant,
                                           .operands = std::move(operands) });
                }
                return AtomPoly(slot->second);
            }

            // Operands sorted by their printed form, so the order they were
            // written in does not matter.
            static void SortOperands(std::vector< Poly > &operands, std::vector< std::string > &printed) {
                std::vector< size_t > order(operands.size());
                for (size_t i = 0; i < order.size(); ++i) {
                    order[i] = i;
                }
                std::sort(order.begin(), order.end(), [&](size_t a, size_t b) {
                    return printed[a] < printed[b];
                });
                std::vector< Poly > sorted_operands;
                std::vector< std::string > sorted_printed;
                sorted_operands.reserve(order.size());
                sorted_printed.reserve(order.size());
                for (const size_t index : order) {
                    sorted_operands.push_back(std::move(operands[index]));
                    sorted_printed.push_back(std::move(printed[index]));
                }
                operands = std::move(sorted_operands);
                printed  = std::move(sorted_printed);
            }

            bool TopBitSet(uint64_t value) const { return ((value >> (bitwidth_ - 1)) & 1) != 0; }

            // Canonical preference between a polynomial and its bitwise complement `~p`:
            // prefers fewer terms first (so `x` always beats `-1 - x`), then numerically
            // smaller coefficients from highest monomial down to the constant term (never
            // ASCII string comparison, which can invert ordering like `"218" < "37"`).
            static bool PrefersFirst(const Poly &a, const Poly &b) {
                if (a.size() != b.size()) {
                    return a.size() < b.size();
                }
                auto a_it = a.rbegin();
                auto b_it = b.rbegin();
                while (a_it != a.rend() && b_it != b.rend()) {
                    if (a_it->first != b_it->first) {
                        return a_it->first < b_it->first;
                    }
                    if (a_it->second != b_it->second) {
                        return a_it->second < b_it->second;
                    }
                    ++a_it;
                    ++b_it;
                }
                return false;
            }

            struct DepthGuard
            {
                Normalizer &n;
                bool ok = true;
                explicit DepthGuard(Normalizer &norm) : n(norm) {
                    ++n.depth_;
                    if (n.failed_ || n.depth_ > 48) {
                        n.failed_ = true;
                        ok        = false;
                    }
                }
                ~DepthGuard() { --n.depth_; }
            };

            // `a ^ b ^ ... ^ constant`. Flattened, each operand read as itself or
            // as its complement - whichever prints first, with the constant
            // taking the difference (`~a == a ^ -1`) - and equal operands
            // cancelled in pairs.
            Poly Xor(const std::vector< Poly > &raw) {
                uint64_t constant = 0;
                std::vector< Poly > operands;
                std::vector< Poly > work(raw.begin(), raw.end());
                while (!work.empty()) {
                    Poly poly = std::move(work.back());
                    work.pop_back();
                    if (const auto value = ConstantOf(poly)) {
                        constant ^= *value;
                        continue;
                    }
                    if (const auto atom = SingleAtom(poly, Expr::Kind::kXor)) {
                        constant ^= atoms_[*atom].constant;
                        for (const auto &operand : atoms_[*atom].operands) {
                            operands.push_back(operand);
                        }
                        continue;
                    }
                    Poly complement = Complement(poly);
                    if (const auto atom = SingleAtom(complement, Expr::Kind::kXor)) {
                        constant ^= mask_ ^ atoms_[*atom].constant;
                        for (const auto &operand : atoms_[*atom].operands) {
                            operands.push_back(operand);
                        }
                        continue;
                    }
                    if (PrefersFirst(complement, poly)) {
                        constant ^= mask_;
                        operands.push_back(std::move(complement));
                    } else {
                        operands.push_back(std::move(poly));
                    }
                }

                std::vector< std::string > printed;
                printed.reserve(operands.size());
                for (const auto &operand : operands) {
                    printed.push_back(Serialize(operand));
                }
                SortOperands(operands, printed);
                std::vector< Poly > kept;
                for (size_t i = 0; i < operands.size();) {
                    if (i + 1 < operands.size() && printed[i] == printed[i + 1]) {
                        i += 2;
                        continue;
                    }
                    kept.push_back(std::move(operands[i]));
                    ++i;
                }
                constant &= mask_;
                return XorOf(std::move(kept), constant);
            }

            // Constant residue of `poly` modulo `2^residue_bits_` when every variable
            // has a fixed residue in `residue_values_` and no non-polynomial atoms remain.
            std::optional< uint64_t > PolyResidue(const Poly &poly, uint32_t bits = 0) const {
                const uint32_t k = bits != 0 ? bits : residue_bits_;
                if (k == 0 || k >= bitwidth_) {
                    return std::nullopt;
                }
                const uint64_t rmask = Bitmask(k);
                uint64_t acc = 0;
                for (const auto &[monomial, coeff] : poly) {
                    const uint64_t term = coeff & rmask;
                    if (term == 0) {
                        // `2^k | coeff`, so `coeff * monomial == 0 (mod 2^k)` for every atom value.
                        continue;
                    }
                    if (!monomial.empty()) {
                        // Even if `term != 0`, an atom `X & M` with `(M & rmask) == 0` is
                        // guaranteed to be `0 (mod 2^k)`.
                        bool forced_zero = false;
                        for (const uint32_t atom_id : monomial) {
                            const Atom &a = atoms_[atom_id];
                            if (a.kind == Expr::Kind::kAnd && (a.constant & rmask) == 0) {
                                forced_zero = true;
                                break;
                            }
                        }
                        if (forced_zero) {
                            continue;
                        }
                        return std::nullopt;
                    }
                    acc = (acc + term) & rmask;
                }
                return acc;
            }

            void RecordZeroMask(const Poly &poly, uint64_t z) {
                z &= mask_;
                if (z != 0 && !poly.empty()) {
                    poly_zero_[Serialize(poly)] |= z;
                }
            }

            uint64_t HighZerosForMax(uint64_t upper) const {
                upper &= mask_;
                if (upper == 0) {
                    return mask_;
                }
                const uint32_t bw = static_cast< uint32_t >(std::bit_width(upper));
                return bw >= bitwidth_ ? 0 : ((~Bitmask(bw)) & mask_);
            }

            // Returns a sound bitmask of bit positions guaranteed to be 0 in `poly`.
            uint64_t KnownZeroMask(const Poly &poly, unsigned zdepth = 0) const {
                if (const auto c = ConstantOf(poly)) {
                    return (~(*c)) & mask_;
                }
                uint64_t z = 0;
                if (const auto it = poly_zero_.find(Serialize(poly)); it != poly_zero_.end()) {
                    z |= it->second;
                }
                if (poly.size() == 1) {
                    const auto &[m, coeff] = *poly.begin();
                    if (coeff == 1 && m.size() == 1) {
                        const Atom &a = atoms_[m[0]];
                        if (a.kind == Expr::Kind::kShr && a.constant > 0 && a.constant < bitwidth_) {
                            z |= (~Bitmask(bitwidth_ - static_cast< uint32_t >(a.constant))) & mask_;
                            if (zdepth < 6 && !a.operands.empty()) {
                                z |= (KnownZeroMask(a.operands[0], zdepth + 1) >> a.constant) & mask_;
                            }
                        } else if (a.kind == Expr::Kind::kAnd) {
                            z |= (~(a.constant & mask_)) & mask_;
                            if (zdepth < 6) {
                                for (const auto &op : a.operands) {
                                    z |= KnownZeroMask(op, zdepth + 1);
                                }
                            }
                        } else if ((a.kind == Expr::Kind::kOr || a.kind == Expr::Kind::kXor) && zdepth < 6) {
                            uint64_t opz = (~(a.constant & mask_)) & mask_;
                            for (const auto &op : a.operands) {
                                opz &= KnownZeroMask(op, zdepth + 1);
                            }
                            z |= opz;
                        } else if (IsComparison(a.kind)) {
                            z |= (~uint64_t{ 1 }) & mask_;
                        }
                    } else if (zdepth < 6) {
                        __uint128_t prod = coeff;
                        bool ok          = true;
                        for (const uint32_t id : m) {
                            const uint64_t atom_max = (~KnownZeroMask(AtomPoly(id), zdepth + 1)) & mask_;
                            prod *= static_cast< __uint128_t >(atom_max);
                            if (prod > static_cast< __uint128_t >(mask_)) {
                                ok = false;
                                break;
                            }
                        }
                        if (ok) {
                            z |= HighZerosForMax(static_cast< uint64_t >(prod));
                        }
                    }
                } else if (zdepth < 4 && poly.size() <= 8) {
                    const uint64_t half = mask_ >> 1;
                    __int128 lo_sum     = 0;
                    __int128 hi_sum     = 0;
                    bool ok             = true;
                    for (const auto &[m, coeff] : poly) {
                        if (m.empty()) {
                            lo_sum += static_cast< __int128 >(coeff);
                            hi_sum += static_cast< __int128 >(coeff);
                            continue;
                        }
                        const bool is_neg   = coeff > half;
                        const uint64_t mag  = is_neg ? ModNeg(coeff, bitwidth_) : coeff;
                        __uint128_t term    = mag;
                        for (const uint32_t id : m) {
                            const uint64_t atom_max = (~KnownZeroMask(AtomPoly(id), zdepth + 1)) & mask_;
                            term *= static_cast< __uint128_t >(atom_max);
                            if (term > static_cast< __uint128_t >(mask_)) {
                                ok = false;
                                break;
                            }
                        }
                        if (!ok) {
                            break;
                        }
                        if (is_neg) {
                            lo_sum -= static_cast< __int128 >(term);
                        } else {
                            hi_sum += static_cast< __int128 >(term);
                        }
                        if (hi_sum > static_cast< __int128 >(mask_)) {
                            ok = false;
                            break;
                        }
                    }
                    if (ok && lo_sum >= 0 && hi_sum <= static_cast< __int128 >(mask_)) {
                        z |= HighZerosForMax(static_cast< uint64_t >(hi_sum));
                    }
                    // Common signed factor `g > 1`: if `poly == g * base (mod 2^w)` and `base` has
                    // a known upper bound `base_max` with `g * base_max <= mask_`, then `g * base`
                    // never wraps mod `2^w`, so `poly <= g * base_max` identically.
                    uint64_t g = 0;
                    const uint64_t sign_lim = uint64_t{ 1 } << (bitwidth_ - 1);
                    for (const auto &[m, coeff] : poly) {
                        if (m.empty()) {
                            continue;
                        }
                        if (coeff == sign_lim) {
                            g = 1;
                            break;
                        }
                        const uint64_t mag = coeff > half ? ModNeg(coeff, bitwidth_) : coeff;
                        g = g == 0 ? mag : std::gcd(g, mag);
                        if (g <= 1) {
                            break;
                        }
                    }
                    if (g > 1) {
                        Poly base;
                        bool divisible = true;
                        for (const auto &[m, coeff] : poly) {
                            if (m.empty()) {
                                if (coeff % g == 0) {
                                    const uint64_t q = coeff / g;
                                    if (q != 0) {
                                        base.emplace(m, q);
                                    }
                                } else {
                                    const uint64_t neg_c = ModNeg(coeff, bitwidth_);
                                    if (neg_c % g == 0) {
                                        const uint64_t q = ModNeg(neg_c / g, bitwidth_);
                                        if (q != 0) {
                                            base.emplace(m, q);
                                        }
                                    } else {
                                        divisible = false;
                                        break;
                                    }
                                }
                            } else {
                                const bool is_neg = coeff > half;
                                const uint64_t mag = is_neg ? ModNeg(coeff, bitwidth_) : coeff;
                                const uint64_t q   = mag / g;
                                base.emplace(m, is_neg ? ModNeg(q, bitwidth_) : q);
                            }
                        }
                        if (divisible && !base.empty()) {
                            const uint64_t base_max = (~KnownZeroMask(base, zdepth + 1)) & mask_;
                            const __uint128_t prod  = static_cast< __uint128_t >(g) * static_cast< __uint128_t >(base_max);
                            if (prod <= static_cast< __uint128_t >(mask_)) {
                                z |= HighZerosForMax(static_cast< uint64_t >(prod));
                            }
                        }
                    }
                }
                // Low zero bits from common power-of-2 factor across all coefficients.
                uint64_t all_coeffs = 0;
                for (const auto &[_, coeff] : poly) {
                    all_coeffs |= coeff;
                }
                if (all_coeffs == 0) {
                    return mask_;
                }
                const uint32_t tz = static_cast< uint32_t >(std::countr_zero(all_coeffs));
                z |= (tz >= bitwidth_ ? mask_ : (tz == 0 ? 0 : Bitmask(tz)));
                // Also propagate low zero bits from known constant residue mod 2^k.
                uint64_t non_const = 0;
                uint64_t const_val = 0;
                for (const auto &[m, coeff] : poly) {
                    if (m.empty()) {
                        const_val = coeff;
                    } else {
                        non_const |= coeff;
                    }
                }
                const uint32_t rk = non_const == 0
                    ? bitwidth_
                    : std::min< uint32_t >(bitwidth_, static_cast< uint32_t >(std::countr_zero(non_const)));
                if (rk > 0) {
                    z |= ((~const_val) & Bitmask(rk));
                }
                if (residue_bits_ > 0) {
                    if (const auto r = PolyResidue(poly, residue_bits_)) {
                        z |= ((~(*r)) & residue_mask_);
                    }
                }
                return z & mask_;
            }

            // Returns a sound bitmask of bit positions guaranteed to be 1 in `poly`.
            uint64_t KnownOneMask(const Poly &poly) const {
                if (const auto c = ConstantOf(poly)) {
                    return (*c) & mask_;
                }
                uint64_t o         = 0;
                uint64_t non_const = 0;
                uint64_t const_val = 0;
                for (const auto &[m, coeff] : poly) {
                    if (m.empty()) {
                        const_val = coeff;
                    } else {
                        non_const |= coeff;
                    }
                }
                const uint32_t rk = non_const == 0
                    ? bitwidth_
                    : std::min< uint32_t >(bitwidth_, static_cast< uint32_t >(std::countr_zero(non_const)));
                if (rk > 0) {
                    o |= (const_val & Bitmask(rk));
                }
                if (residue_bits_ > 0) {
                    if (const auto r = PolyResidue(poly, residue_bits_)) {
                        o |= ((*r) & residue_mask_);
                    }
                }
                return o & mask_;
            }

            // Extracts an exact bit-independent truth table `T : {0,1}^m -> {0,1}` when `poly` is a
            // zero-carry linear MBA over <= 5 base atoms (constant term 0 or -1, small signed coeffs,
            // and `g(b) in {0, 1}` or `{-1, 0}` for every `b in {0, 1}^m` in exact integer arithmetic).
            bool TryExtractBitwiseTruthTable(
                const Poly &poly, std::vector< uint32_t > &base_atoms,
                std::vector< std::pair< uint32_t, int64_t > > &terms, int64_t &const_bias
            ) const {
                if (bitwidth_ < 2) {
                    return false;
                }
                const uint64_t half = uint64_t{ 1 } << (bitwidth_ - 1);
                const_bias          = 0;
                terms.clear();
                for (const auto &[monomial, coeff] : poly) {
                    if (monomial.empty()) {
                        if (coeff == mask_) {
                            const_bias = 1; // -1 = sum_j 2^j * 1 -> adds +1 to every bit
                        } else if (coeff != 0) {
                            return false;
                        }
                        continue;
                    }
                    if (monomial.size() != 1) {
                        return false;
                    }
                    int64_t sc = 0;
                    if (coeff < half) {
                        if (coeff > 64) {
                            return false;
                        }
                        sc = static_cast< int64_t >(coeff);
                    } else {
                        const uint64_t mag = (mask_ - coeff) + 1;
                        if (mag > 64) {
                            return false;
                        }
                        sc = -static_cast< int64_t >(mag);
                    }
                    const uint32_t id = monomial[0];
                    const Atom &a     = atoms_[id];
                    uint32_t subset   = 0;
                    auto add_base     = [&](uint32_t atom_id) -> bool {
                        for (size_t i = 0; i < base_atoms.size(); ++i) {
                            if (base_atoms[i] == atom_id) {
                                subset |= uint32_t{ 1 } << i;
                                return true;
                            }
                        }
                        if (base_atoms.size() >= 5) {
                            return false;
                        }
                        subset |= uint32_t{ 1 } << base_atoms.size();
                        base_atoms.push_back(atom_id);
                        return true;
                    };
                    bool decomposed = false;
                    if (a.kind == Expr::Kind::kAnd && a.operands.size() >= 2) {
                        const size_t saved_n = base_atoms.size();
                        decomposed           = true;
                        for (const auto &op : a.operands) {
                            if (a.constant == mask_) {
                                if (op.size() == 1 && op.begin()->second == 1 && op.begin()->first.size() == 1) {
                                    if (!add_base(op.begin()->first[0])) {
                                        return false;
                                    }
                                } else {
                                    decomposed = false;
                                    break;
                                }
                            } else {
                                const uint64_t cleared = (~a.constant) & mask_;
                                if (op.size() == 1 && op.begin()->second == 1 && op.begin()->first.size() == 1
                                    && (cleared & ~KnownZeroMask(op)) == 0)
                                {
                                    if (!add_base(op.begin()->first[0])) {
                                        return false;
                                    }
                                } else {
                                    std::string key = std::to_string(static_cast< int >(Expr::Kind::kAnd));
                                    key += "/0/";
                                    key += std::to_string(a.constant);
                                    key += '[';
                                    key += Serialize(op);
                                    key += ']';
                                    const auto it = ids_.find(key);
                                    if (it == ids_.end() || !add_base(it->second)) {
                                        decomposed = false;
                                        break;
                                    }
                                }
                            }
                        }
                        if (!decomposed) {
                            base_atoms.resize(saved_n);
                            subset = 0;
                        }
                    }
                    if (!decomposed && !add_base(id)) {
                        return false;
                    }
                    terms.emplace_back(subset, sc);
                }
                return true;
            }

            // Per-bit fallback for `TryBitwiseCompose` when operands carry arbitrary constant
            // masks (e.g. `((x ^ y) ^ K)` produced by `NormalizeBitwiseSubtree`), unifying
            // Poly-level and AST-level bitwise composition into the exact same per-bit Möbius
            // normal form over <= 4 base atoms.
            std::optional< Poly > TryPerBitBitwiseCompose(Expr::Kind kind, const std::vector< Poly > &kept) {
                const uint64_t half = uint64_t{ 1 } << (bitwidth_ - 1);
                struct MaskedTerm
                {
                    uint32_t subset = 0;
                    uint64_t mask   = 0;
                    int64_t sc      = 0;
                };
                std::vector< uint32_t > base_atoms;
                std::vector< std::vector< MaskedTerm > > all_terms(kept.size());
                std::vector< uint64_t > all_const(kept.size(), 0);
                auto add_base = [&](uint32_t atom_id, uint32_t &subset) -> bool {
                    for (size_t i = 0; i < base_atoms.size(); ++i) {
                        if (base_atoms[i] == atom_id) {
                            subset |= uint32_t{ 1 } << i;
                            return true;
                        }
                    }
                    if (base_atoms.size() >= 4) {
                        return false;
                    }
                    subset |= uint32_t{ 1 } << base_atoms.size();
                    base_atoms.push_back(atom_id);
                    return true;
                };
                for (size_t idx = 0; idx < kept.size(); ++idx) {
                    for (const auto &[monomial, coeff] : kept[idx]) {
                        if (monomial.empty()) {
                            all_const[idx] = coeff & mask_;
                            continue;
                        }
                        if (monomial.size() != 1) {
                            return std::nullopt;
                        }
                        int64_t sc = 0;
                        if (coeff < half) {
                            if (coeff > 16) {
                                return std::nullopt;
                            }
                            sc = static_cast< int64_t >(coeff);
                        } else {
                            const uint64_t mag = (mask_ - coeff) + 1;
                            if (mag > 16) {
                                return std::nullopt;
                            }
                            sc = -static_cast< int64_t >(mag);
                        }
                        const uint32_t id = monomial[0];
                        const Atom &a     = atoms_[id];
                        uint32_t subset   = 0;
                        uint64_t tmask    = mask_;
                        bool decomposed   = false;
                        if (a.kind == Expr::Kind::kAnd && !a.operands.empty()) {
                            const size_t saved_n = base_atoms.size();
                            decomposed           = true;
                            for (const auto &op : a.operands) {
                                if (op.size() == 1 && op.begin()->second == 1 && op.begin()->first.size() == 1) {
                                    if (!add_base(op.begin()->first[0], subset)) {
                                        return std::nullopt;
                                    }
                                } else {
                                    decomposed = false;
                                    break;
                                }
                            }
                            if (decomposed) {
                                tmask = a.constant & mask_;
                            } else {
                                base_atoms.resize(saved_n);
                                subset = 0;
                            }
                        }
                        if (!decomposed && !add_base(id, subset)) {
                            return std::nullopt;
                        }
                        all_terms[idx].push_back(MaskedTerm{ subset, tmask, sc });
                    }
                }
                const size_t m = base_atoms.size();
                if (m == 0 || m > 4) {
                    return std::nullopt;
                }
                std::array< uint64_t, 4 > atom_zero{};
                for (size_t i = 0; i < m; ++i) {
                    atom_zero[i] = KnownZeroMask(AtomPoly(base_atoms[i]));
                }
                const size_t rows = size_t{ 1 } << m;
                std::array< uint64_t, 16 > combined{};
                combined.fill(kind == Expr::Kind::kAnd ? mask_ : 0ULL);
                for (size_t idx = 0; idx < kept.size(); ++idx) {
                    std::array< uint64_t, 16 > tt{};
                    for (uint32_t bit = 0; bit < bitwidth_; ++bit) {
                        const uint64_t bmask = uint64_t{ 1 } << bit;
                        const int64_t cbit   = (all_const[idx] & bmask) != 0 ? 1 : 0;
                        size_t live_vars     = 0;
                        for (size_t i = 0; i < m; ++i) {
                            if ((atom_zero[i] & bmask) == 0) {
                                live_vars |= size_t{ 1 } << i;
                            }
                        }
                        for (size_t r = 0; r < rows; ++r) {
                            const size_t r_eff = r & live_vars;
                            int64_t sum        = cbit;
                            for (const auto &t : all_terms[idx]) {
                                if ((t.mask & bmask) != 0 && (r_eff & t.subset) == t.subset) {
                                    sum += t.sc;
                                }
                            }
                            if (sum != 0 && sum != 1) {
                                return std::nullopt;
                            }
                            if (sum == 1) {
                                tt[r] |= bmask;
                            }
                        }
                    }
                    for (size_t r = 0; r < rows; ++r) {
                        if (kind == Expr::Kind::kAnd) {
                            combined[r] &= tt[r];
                        } else if (kind == Expr::Kind::kOr) {
                            combined[r] |= tt[r];
                        } else {
                            combined[r] ^= tt[r];
                        }
                    }
                }
                uint64_t any_one = 0;
                for (size_t r = 0; r < rows; ++r) {
                    combined[r] &= mask_;
                    any_one |= combined[r];
                }
                // Deduplicate bit positions by their truth-table column pattern across `rows`,
                // then run O(m * 2^m) Fast Möbius Transform once per distinct bit class instead
                // of O(bitwidth * 3^m).
                std::vector< std::pair< uint64_t, uint64_t > > bit_classes; // (pattern_bits, bit_mask)
                bit_classes.reserve(8);
                for (uint32_t bit = 0; bit < bitwidth_; ++bit) {
                    uint64_t pat = 0;
                    for (size_t r = 0; r < rows; ++r) {
                        if (((combined[r] >> bit) & 1ULL) != 0) {
                            pat |= uint64_t{ 1 } << r;
                        }
                    }
                    const uint64_t bmask = uint64_t{ 1 } << bit;
                    bool found = false;
                    for (auto &[p, cm] : bit_classes) {
                        if (p == pat) {
                            cm |= bmask;
                            found = true;
                            break;
                        }
                    }
                    if (!found) {
                        bit_classes.emplace_back(pat, bmask);
                    }
                }
                std::array< std::array< uint64_t, 17 >, 16 > subset_coeff_masks{};
                for (const auto &[pat, bmask] : bit_classes) {
                    std::array< int, 16 > mu{};
                    for (size_t r = 0; r < rows; ++r) {
                        mu[r] = static_cast< int >((pat >> r) & 1ULL);
                    }
                    for (size_t i = 0; i < m; ++i) {
                        const size_t bit = size_t{ 1 } << i;
                        for (size_t s = 0; s < rows; ++s) {
                            if ((s & bit) != 0) {
                                mu[s] -= mu[s ^ bit];
                            }
                        }
                    }
                    for (size_t s = 1; s < rows; ++s) {
                        if (mu[s] != 0) {
                            subset_coeff_masks[s][static_cast< size_t >(mu[s] + 8)] |= bmask;
                        }
                    }
                }
                Poly result = Constant(combined[0]);
                for (size_t s = 1; s < rows; ++s) {
                    const auto &coeff_masks = subset_coeff_masks[s];
                    bool any_nonzero = false;
                    for (int mu = -8; mu <= 8; ++mu) {
                        if (mu != 0 && (coeff_masks[static_cast< size_t >(mu + 8)] & mask_) != 0) {
                            any_nonzero = true;
                            break;
                        }
                    }
                    if (!any_nonzero) {
                        continue;
                    }
                    std::vector< Poly > conj;
                    conj.reserve(m);
                    for (size_t i = 0; i < m; ++i) {
                        if ((s & (size_t{ 1 } << i)) != 0) {
                            conj.push_back(AtomPoly(base_atoms[i]));
                        }
                    }
                    for (int mu = -8; mu <= 8; ++mu) {
                        if (mu == 0) {
                            continue;
                        }
                        const uint64_t cmask = coeff_masks[static_cast< size_t >(mu + 8)] & mask_;
                        if (cmask == 0) {
                            continue;
                        }
                        std::vector< Poly > ops = conj;
                        if (cmask != mask_) {
                            ops.push_back(Constant(cmask));
                        }
                        Poly term = ops.size() == 1 ? std::move(ops[0])
                                                    : AndOr(Expr::Kind::kAnd, ops, /*allow_compose=*/false);
                        if (failed_) {
                            return std::nullopt;
                        }
                        const uint64_t c = mu > 0 ? (static_cast< uint64_t >(mu) & mask_)
                                                  : ModNeg(static_cast< uint64_t >(-mu) & mask_, bitwidth_);
                        AddInto(result, c == 1 ? term : Multiply(Constant(c), term));
                        if (result.size() > limits_.max_terms) {
                            failed_ = true;
                            return std::nullopt;
                        }
                    }
                }
                RecordZeroMask(result, (~any_one) & mask_);
                return result;
            }

            // Attempts to evaluate `kind` (`kAnd`, `kOr`, `kXor`) across `kept` (`size >= 2`) via
            // exact Boolean truth tables + Möbius inversion over <= 5 shared base atoms.
            std::optional< Poly > TryBitwiseCompose(Expr::Kind kind, const std::vector< Poly > &kept) {
                if (!expand_mba_ || bitwidth_ < 2 || kept.size() < 2) {
                    return std::nullopt;
                }
                std::vector< uint32_t > base_atoms;
                std::vector< std::vector< std::pair< uint32_t, int64_t > > > all_terms(kept.size());
                std::vector< int64_t > all_bias(kept.size(), 0);
                bool unmasked_ok = true;
                for (size_t idx = 0; idx < kept.size(); ++idx) {
                    if (!TryExtractBitwiseTruthTable(kept[idx], base_atoms, all_terms[idx], all_bias[idx])) {
                        unmasked_ok = false;
                        break;
                    }
                }
                if (!unmasked_ok) {
                    return TryPerBitBitwiseCompose(kind, kept);
                }
                const size_t m = base_atoms.size();
                if (m > 5) {
                    return std::nullopt;
                }
                const size_t rows = size_t{ 1 } << m;
                std::vector< uint8_t > combined(rows, kind == Expr::Kind::kAnd ? 1 : 0);
                for (size_t idx = 0; idx < kept.size(); ++idx) {
                    for (size_t b = 0; b < rows; ++b) {
                        int64_t sum = all_bias[idx];
                        for (const auto &[subset, sc] : all_terms[idx]) {
                            if ((b & subset) == subset) {
                                sum += sc;
                            }
                        }
                        if (sum != 0 && sum != 1) {
                            return std::nullopt;
                        }
                        const uint8_t bit = static_cast< uint8_t >(sum);
                        if (kind == Expr::Kind::kAnd) {
                            combined[b] &= bit;
                        } else if (kind == Expr::Kind::kOr) {
                            combined[b] |= bit;
                        } else {
                            combined[b] ^= bit;
                        }
                    }
                }
                // Fast Möbius inversion over the Boolean lattice: `mu[S] = sum_{R subset S} (-1)^|S\R| T[R]`.
                std::vector< int64_t > mu(rows, 0);
                for (size_t b = 0; b < rows; ++b) {
                    mu[b] = combined[b];
                }
                for (size_t i = 0; i < m; ++i) {
                    const size_t bit = size_t{ 1 } << i;
                    for (size_t s = 0; s < rows; ++s) {
                        if ((s & bit) != 0) {
                            mu[s] -= mu[s ^ bit];
                        }
                    }
                }
                Poly result;
                if (mu[0] != 0) {
                    // `T(0) == 1` contributes `-1 = mask_` (all 1-bits).
                    result = Constant(mask_);
                }
                for (size_t s = 1; s < rows; ++s) {
                    if (mu[s] == 0) {
                        continue;
                    }
                    const uint64_t c = mu[s] > 0 ? (static_cast< uint64_t >(mu[s]) & mask_)
                                                 : ModNeg(static_cast< uint64_t >(-mu[s]) & mask_, bitwidth_);
                    if (c == 0) {
                        continue;
                    }
                    std::vector< Poly > conj;
                    for (size_t i = 0; i < m; ++i) {
                        if ((s & (size_t{ 1 } << i)) != 0) {
                            conj.push_back(AtomPoly(base_atoms[i]));
                        }
                    }
                    Poly atom = conj.size() == 1 ? std::move(conj[0])
                                                 : AndOr(Expr::Kind::kAnd, conj, /*allow_compose=*/false);
                    if (failed_) {
                        return std::nullopt;
                    }
                    AddInto(result, Multiply(Constant(c), atom));
                    if (result.size() > limits_.max_terms) {
                        failed_ = true;
                        return std::nullopt;
                    }
                }
                return result;
            }

            // Universal ring identity under even scale `2^k`: only the low `w - k` bits of a
            // `kAnd` atom affect `2^k * atom (mod 2^w)`:
            //  1. If `atom.constant` is zero on all low `w - k` bits, the term is 0.
            //  2. Any dead high bits (`>= w - k`) in an operand's constant term drop out:
            //     `2^k * (X & (Y + 2^(w-k) * c)) == 2^k * (X & Y) (mod 2^w)`.
            //  3. Modulo-`2^(w-k)` complement polarity: if `Q = (-1 - op)` with constant trimmed
            //     mod `2^(w-k)` satisfies `PrefersFirst(Q, op)`, then
            //     `2^k * (A & op) == 2^k * A - 2^k * (A & Q) (mod 2^w)`.
            void ReduceScaledAnds(Poly &poly) {
                if (!expand_mba_ || failed_ || bitwidth_ < 2 || poly.empty()) {
                    return;
                }
                auto trim_const = [](Poly p, uint64_t low_mask) -> Poly {
                    if (const auto c_it = p.find(Monomial{}); c_it != p.end()) {
                        const uint64_t trimmed = c_it->second & low_mask;
                        if (trimmed == 0) {
                            p.erase(c_it);
                        } else {
                            c_it->second = trimmed;
                        }
                    }
                    return p;
                };
                for (int pass = 0; pass < 4 && !failed_; ++pass) {
                    std::vector< std::pair< uint32_t, uint64_t > > matches;
                    for (const auto &[monomial, coeff] : poly) {
                        if (monomial.size() != 1 || (coeff & 1ULL) != 0) {
                            continue;
                        }
                        const Atom &a = atoms_[monomial[0]];
                        if (a.kind != Expr::Kind::kAnd) {
                            continue;
                        }
                        const uint32_t k = static_cast< uint32_t >(std::countr_zero(coeff));
                        if (k == 0 || k >= bitwidth_) {
                            continue;
                        }
                        const uint64_t low_mask = Bitmask(bitwidth_ - k);
                        if ((a.constant & low_mask) == 0) {
                            matches.emplace_back(monomial[0], coeff);
                            continue;
                        }
                        bool needs_reduce = false;
                        for (const auto &op : a.operands) {
                            const auto c_it = op.find(Monomial{});
                            if (c_it != op.end() && (c_it->second & ~low_mask) != 0) {
                                needs_reduce = true;
                                break;
                            }
                            const Poly comp_mod = trim_const(Complement(op), low_mask);
                            if (PrefersFirst(comp_mod, op)) {
                                needs_reduce = true;
                                break;
                            }
                        }
                        if (needs_reduce) {
                            matches.emplace_back(monomial[0], coeff);
                        }
                    }
                    if (matches.empty()) {
                        break;
                    }
                    for (const auto &[id, coeff] : matches) {
                        poly.erase(Monomial{ id });
                        const uint32_t k        = static_cast< uint32_t >(std::countr_zero(coeff));
                        const uint64_t low_mask = Bitmask(bitwidth_ - k);
                        const Atom a            = atoms_[id];
                        if ((a.constant & low_mask) == 0) {
                            continue;
                        }
                        std::vector< Poly > new_ops;
                        new_ops.reserve(a.operands.size() + 1);
                        size_t flip_idx = a.operands.size();
                        Poly flipped_op;
                        for (size_t i = 0; i < a.operands.size(); ++i) {
                            Poly op = trim_const(a.operands[i], low_mask);
                            if (flip_idx == a.operands.size()) {
                                Poly comp_mod = trim_const(Complement(op), low_mask);
                                if (PrefersFirst(comp_mod, op)) {
                                    flip_idx   = i;
                                    flipped_op = std::move(comp_mod);
                                }
                            }
                            new_ops.push_back(std::move(op));
                        }
                        Poly rebuilt;
                        if (flip_idx < new_ops.size()) {
                            std::vector< Poly > without = new_ops;
                            without.erase(without.begin() + static_cast< ptrdiff_t >(flip_idx));
                            if (a.constant != mask_) {
                                without.push_back(Constant(a.constant & low_mask));
                            }
                            Poly rest = without.empty()      ? Constant(low_mask)
                                      : without.size() == 1  ? without[0]
                                                             : AndOr(Expr::Kind::kAnd, without);
                            without.push_back(std::move(flipped_op));
                            Poly sub = AndOr(Expr::Kind::kAnd, without);
                            rebuilt  = std::move(rest);
                            AddInto(rebuilt, sub, /*negate=*/true);
                        } else {
                            if (a.constant != mask_) {
                                new_ops.push_back(Constant(a.constant));
                            }
                            rebuilt = AndOr(Expr::Kind::kAnd, new_ops);
                        }
                        AddInto(poly, Multiply(Constant(coeff), rebuilt));
                        if (poly.size() > limits_.max_terms) {
                            failed_ = true;
                            return;
                        }
                    }
                }
            }

            // Applies universal ring identity `2^s * (X >>_u s) == X - (X & (2^s - 1)) (mod 2^w)`.
            void ReduceScaledShifts(Poly &poly) {
                if (!expand_mba_ || failed_ || poly.empty()) {
                    return;
                }
                for (int pass = 0; pass < 4 && !failed_; ++pass) {
                    std::vector< std::pair< uint32_t, uint64_t > > matches;
                    for (const auto &[monomial, coeff] : poly) {
                        if (monomial.size() != 1) {
                            continue;
                        }
                        const Atom &a = atoms_[monomial[0]];
                        if (a.kind != Expr::Kind::kShr || a.operands.size() != 1 || a.constant == 0
                            || a.constant >= bitwidth_)
                        {
                            continue;
                        }
                        const uint64_t low_mask = Bitmask(static_cast< uint32_t >(a.constant));
                        if ((coeff & low_mask) == 0) {
                            matches.emplace_back(monomial[0], coeff);
                        }
                    }
                    if (matches.empty()) {
                        break;
                    }
                    for (const auto &[id, coeff] : matches) {
                        poly.erase(Monomial{ id });
                        const Atom &a           = atoms_[id];
                        const uint32_t s        = static_cast< uint32_t >(a.constant);
                        const uint64_t q        = coeff >> s;
                        const uint64_t low_mask = Bitmask(s);
                        Poly x                  = a.operands[0];
                        Poly low                = AndOr(Expr::Kind::kAnd, { x, Constant(low_mask) }, false);
                        AddInto(x, low, /*negate=*/true);
                        AddInto(poly, Multiply(Constant(q), x));
                        if (poly.size() > limits_.max_terms) {
                            failed_ = true;
                            return;
                        }
                    }
                }
            }

            // Rewrites exact carry-in halving combinations in a polynomial:
            //  - `uavg_floor`: `c * (S >> 1) + 2^(w-1) * [S <u B]` (c odd)
            //        == `c * (((S - B) & B) + (((S - B) ^ B) >> 1))`
            //  - `sdiff_half`: `c * ((A - B) >> 1) + 2^(w-1) * [A <u B]` (c odd)
            //        == `c * (((A ^ B) >> 1) - (~A & B))`
            //  - `neg_half`:   `c * ((-X) >> 1) + 2^(w-1) * [X == 0]` (c odd)
            //        == `2^(w-1) + c * ((X >> 1) - X)`
            void ReduceHalvingCarry(Poly &poly) {
                if (!expand_mba_ || failed_ || bitwidth_ < 2 || poly.size() < 2) {
                    return;
                }
                const uint64_t msb = uint64_t{ 1 } << (bitwidth_ - 1);
                for (int round = 0; round < 8 && !failed_; ++round) {
                    bool rewrote = false;
                    std::vector< std::pair< uint32_t, uint64_t > > shrs;
                    std::vector< uint32_t > ults;
                    std::vector< uint32_t > eqs;
                    for (const auto &[monomial, coeff] : poly) {
                        if (monomial.size() != 1) {
                            continue;
                        }
                        const Atom &a = atoms_[monomial[0]];
                        if (a.kind == Expr::Kind::kShr && a.constant == 1 && a.operands.size() == 1
                            && (coeff & 1) != 0)
                        {
                            shrs.emplace_back(monomial[0], coeff);
                        } else if (a.kind == Expr::Kind::kCmpUlt && a.operands.size() == 2 && coeff == msb) {
                            ults.push_back(monomial[0]);
                        } else if (a.kind == Expr::Kind::kCmpEq && a.operands.size() == 2 && coeff == msb) {
                            eqs.push_back(monomial[0]);
                        }
                    }
                    if (shrs.empty() || (ults.empty() && eqs.empty())) {
                        break;
                    }
                    for (const auto &[shr_id, c] : shrs) {
                        const Poly s = atoms_[shr_id].operands[0];
                        for (const uint32_t ult_id : ults) {
                            const Poly l = atoms_[ult_id].operands[0];
                            const Poly r = atoms_[ult_id].operands[1];
                            if (l == s) {
                                // `uavg_floor`: `A = S - R`, `B = R`.
                                Poly a = s;
                                AddInto(a, r, /*negate=*/true);
                                Poly both = AndOr(Expr::Kind::kAnd, { a, r });
                                Poly x    = Xor({ a, r });
                                Poly repl = both;
                                AddInto(repl, MakeShr(std::move(x), 1));
                                poly.erase(Monomial{ shr_id });
                                poly.erase(Monomial{ ult_id });
                                AddInto(poly, Multiply(Constant(c), repl));
                                rewrote = true;
                                break;
                            }
                            Poly diff = l;
                            AddInto(diff, r, /*negate=*/true);
                            if (diff == s) {
                                // `sdiff_half`: `A = L`, `B = R`, `S = A - B`:
                                // `((A - B) >> 1) + 2^(w-1) * [A <u B] == ((A ^ B) >> 1) - (~A & B)`.
                                Poly x           = Xor({ l, r });
                                Poly not_a_and_b = AndOr(Expr::Kind::kAnd, { Complement(l), r });
                                Poly repl        = MakeShr(std::move(x), 1);
                                AddInto(repl, not_a_and_b, /*negate=*/true);
                                poly.erase(Monomial{ shr_id });
                                poly.erase(Monomial{ ult_id });
                                AddInto(poly, Multiply(Constant(c), repl));
                                rewrote = true;
                                break;
                            }
                            if (Complement(diff) == s) {
                                // Complemented `sdiff_half`: `S = ~(L - R)`, so
                                // `(L - R) >> 1 == (2^(w-1) - 1) - (S >> 1)` and
                                // `c * (S >> 1) + 2^(w-1) * [L <u R] == c * (2^(w-1) - 1) - c * (((L ^ R) >> 1) - (~L & R))`.
                                Poly x           = Xor({ l, r });
                                Poly not_a_and_b = AndOr(Expr::Kind::kAnd, { Complement(l), r });
                                Poly sdiff       = MakeShr(std::move(x), 1);
                                AddInto(sdiff, not_a_and_b, /*negate=*/true);
                                Poly repl = Constant(msb - 1);
                                AddInto(repl, sdiff, /*negate=*/true);
                                poly.erase(Monomial{ shr_id });
                                poly.erase(Monomial{ ult_id });
                                AddInto(poly, Multiply(Constant(c), repl));
                                rewrote = true;
                                break;
                            }
                        }
                        if (rewrote) {
                            break;
                        }
                        for (const uint32_t eq_id : eqs) {
                            const Poly l = atoms_[eq_id].operands[0];
                            const Poly r = atoms_[eq_id].operands[1];
                            Poly diff    = l;
                            AddInto(diff, r, /*negate=*/true);
                            Poly neg_s = Negate(s);
                            if (neg_s == diff || (s == diff && PrefersFirst(neg_s, s))) {
                                // `c * ((-X) >> 1) + msb * [X == 0] == msb + c * ((X >> 1) - X)` (c odd).
                                Poly x    = neg_s;
                                Poly repl = MakeShr(x, 1);
                                AddInto(repl, x, /*negate=*/true);
                                poly.erase(Monomial{ shr_id });
                                poly.erase(Monomial{ eq_id });
                                AddInto(poly, Constant(msb));
                                AddInto(poly, Multiply(Constant(c), repl));
                                rewrote = true;
                                break;
                            }
                        }
                        if (rewrote) {
                            break;
                        }
                    }
                    if (!rewrote) {
                        break;
                    }
                    if (poly.size() > limits_.max_terms) {
                        failed_ = true;
                        return;
                    }
                }
            }

            // Exact `s == 1` unit-offset normalization applied at Add / Run level (after
            // enclosing `BitwiseOr(..., msb)` has already folded via `KnownZeroMask` on `kShr`):
            //   `(Y + 1) >> 1 == (Y >> 1) + (Y & 1) + 2^(w-1) * [Y + 1 == 0]`
            //   `(Y - 1) >> 1 == (Y >> 1) + (Y & 1) - 1 + 2^(w-1) * [Y == 0]`
            void ReduceUnitOffsetShr(Poly &poly) {
                if (!expand_mba_ || failed_ || bitwidth_ < 2 || poly.empty()) {
                    return;
                }
                std::vector< std::pair< uint32_t, uint64_t > > matches;
                for (const auto &[monomial, coeff] : poly) {
                    if (monomial.size() != 1) {
                        continue;
                    }
                    const Atom &a = atoms_[monomial[0]];
                    if (a.kind != Expr::Kind::kShr || a.constant != 1 || a.operands.size() != 1) {
                        continue;
                    }
                    const Poly &op = a.operands[0];
                    const auto c_it = op.find(Monomial{});
                    if (c_it != op.end() && op.size() >= 2 && (c_it->second == 1 || c_it->second == mask_)) {
                        matches.emplace_back(monomial[0], coeff);
                    }
                }
                if (matches.empty()) {
                    return;
                }
                for (const auto &[id, coeff] : matches) {
                    poly.erase(Monomial{ id });
                    const Poly op       = atoms_[id].operands[0];
                    const bool is_plus  = op.at(Monomial{}) == 1;
                    Poly y              = op;
                    y.erase(Monomial{});
                    Poly res = MakeShr(y, 1);
                    AddInto(res, AndOr(Expr::Kind::kAnd, { y, Constant(1) }, false));
                    if (!is_plus) {
                        AddInto(res, Constant(mask_));
                    }
                    Poly eq_zero = MakeCmpEq(is_plus ? op : y, Constant(0));
                    AddInto(res, Multiply(Constant(uint64_t{ 1 } << (bitwidth_ - 1)), eq_zero));
                    AddInto(poly, Multiply(Constant(coeff), res));
                    if (poly.size() > limits_.max_terms) {
                        failed_ = true;
                        return;
                    }
                }
            }

            Poly MakeShr(Poly operand, uint64_t amount) {
                DepthGuard guard(*this);
                if (!guard.ok) {
                    return {};
                }
                if (amount >= bitwidth_) {
                    return {};
                }
                if (amount == 0) {
                    return operand;
                }
                if (const auto value = ConstantOf(operand)) {
                    return Constant(ModShr(*value, amount, bitwidth_));
                }
                if (expand_mba_) {
                    MergeDisjointMasks(operand);
                    ReduceHalvingCarry(operand);
                    ReduceUnitOffsetShr(operand);
                    ReduceScaledShifts(operand);
                    ReduceScaledAnds(operand);
                    if (failed_) {
                        return {};
                    }
                    if (const auto value = ConstantOf(operand)) {
                        return Constant(ModShr(*value, amount, bitwidth_));
                    }
                    // Universal complement-shift identity: `(~X) >>_u s == (mask_ >>_u s) - (X >>_u s)`.
                    // Only fires when `~X` has strictly fewer terms than `X` (e.g. `~v = -1 - v` -> `v`,
                    // `~(a ^ b) = -1 - a - b + 2(a&b)` -> `a ^ b`), avoiding perturbation of canonical
                    // multi-term shift-mask polynomials.
                    Poly comp = Complement(operand);
                    if (comp.size() < operand.size()) {
                        Poly out = Constant(ModShr(mask_, amount, bitwidth_));
                        AddInto(out, MakeShr(std::move(comp), amount), /*negate=*/true);
                        if (out.size() > limits_.max_terms) {
                            failed_ = true;
                            return {};
                        }
                        RecordZeroMask(out, (~Bitmask(bitwidth_ - static_cast< uint32_t >(amount))) & mask_);
                        return out;
                    }
                    // Universal even-factor extraction: if all non-constant coefficients are
                    // divisible by `2^s`, `(2^s * Q + c) >>_u s == (Q + (c >> s)) & (2^(w-s) - 1)`.
                    const uint32_t s        = static_cast< uint32_t >(amount);
                    const uint64_t low_mask = Bitmask(s);
                    bool all_div            = true;
                    for (const auto &[m, coeff] : operand) {
                        if (!m.empty() && (coeff & low_mask) != 0) {
                            all_div = false;
                            break;
                        }
                    }
                    if (all_div) {
                        const uint64_t rem_mask = Bitmask(bitwidth_ - s);
                        const uint64_t sign_bit = uint64_t{ 1 } << (bitwidth_ - s - 1);
                        const uint64_t sign_ext = (~rem_mask) & mask_;
                        Poly q;
                        for (const auto &[m, coeff] : operand) {
                            uint64_t shifted = (coeff >> s) & rem_mask;
                            if ((shifted & sign_bit) != 0) {
                                shifted |= sign_ext;
                            }
                            if (shifted != 0) {
                                q.emplace(m, shifted);
                            }
                        }
                        return AndOr(Expr::Kind::kAnd, { std::move(q), Constant(rem_mask) });
                    }
                }
                std::vector< Poly > operands;
                operands.push_back(std::move(operand));
                return Intern(Expr::Kind::kShr, amount, std::move(operands));
            }

            Poly MakeCmpEq(Poly lhs, Poly rhs) {
                const auto a = ConstantOf(lhs);
                const auto b = ConstantOf(rhs);
                if (a && b) {
                    return Constant(ModCmpEq(*a, *b, bitwidth_));
                }
                if (expand_mba_) {
                    // Canonicalize `A == B` to `diff == 0` where `diff` chooses canonical sign
                    // between `A - B` and `B - A`, so `def1 == def2` and `(def1 - def2) == 0`
                    // intern to the exact same comparison atom.
                    Poly diff = std::move(lhs);
                    AddInto(diff, rhs, /*negate=*/true);
                    if (const auto c = ConstantOf(diff)) {
                        return Constant(*c == 0 ? 1 : 0);
                    }
                    Poly neg_diff = Negate(diff);
                    if (PrefersFirst(neg_diff, diff)) {
                        diff = std::move(neg_diff);
                    }
                    std::vector< Poly > operands;
                    operands.push_back(std::move(diff));
                    operands.push_back(Constant(0));
                    return Intern(Expr::Kind::kCmpEq, 0, std::move(operands));
                }
                if (Serialize(rhs) < Serialize(lhs)) {
                    std::swap(lhs, rhs);
                }
                std::vector< Poly > operands;
                operands.push_back(std::move(lhs));
                operands.push_back(std::move(rhs));
                return Intern(Expr::Kind::kCmpEq, 0, std::move(operands));
            }

            // The canonical spelling of `kept[0] ^ ... ^ constant`, operands
            // already sorted, distinct and in their chosen polarity.
            Poly XorOf(std::vector< Poly > kept, uint64_t constant) {
                DepthGuard guard(*this);
                if (!guard.ok) {
                    return {};
                }
                if (kept.empty()) {
                    return Constant(constant);
                }
                // `a ^ 2^(w-1) == a + 2^(w-1) (mod 2^w)` (MSB flip has no carry-out).
                if (kept.size() == 1 && constant == (uint64_t{ 1 } << (bitwidth_ - 1))) {
                    Poly out = std::move(kept[0]);
                    AddInto(out, Constant(constant));
                    return out;
                }
                // Low-k-bit XOR with a known residue `r_P (mod 2^k)` is an exact integer
                // delta `P + ((r_P ^ C) - r_P) mod 2^w` (works both under residue splitting
                // and unconditionally when `P` has all non-constant terms divisible by `2^k`).
                if (kept.size() == 1 && constant != 0) {
                    uint32_t k = 0;
                    if (residue_bits_ > 0 && (constant & ~residue_mask_) == 0) {
                        k = residue_bits_;
                    } else if (constant < 16) {
                        k = 64U - static_cast< uint32_t >(std::countl_zero(constant));
                    }
                    if (k > 0) {
                        if (const auto r = PolyResidue(kept[0], k)) {
                            const uint64_t delta = ModSub(*r ^ constant, *r, bitwidth_);
                            Poly out             = std::move(kept[0]);
                            AddInto(out, Constant(delta));
                            return out;
                        }
                    }
                }
                // A constant with its top bit set is spelled as the complement
                // of the xor with the constant's complement, so that `a ^ c` and
                // `~(a ^ ~c)` reach the same atom.
                if (TopBitSet(constant)) {
                    return Complement(XorOf(std::move(kept), constant ^ mask_));
                }
                if (kept.size() == 1 && constant == 0) {
                    return std::move(kept[0]);
                }
                if (expand_mba_) {
                    uint64_t xor_zero = (~constant) & mask_;
                    for (const auto &op : kept) {
                        xor_zero &= KnownZeroMask(op);
                    }
                    if (kept.size() >= 2 || (kept.size() == 1 && constant != 0)) {
                        std::vector< Poly > compose_ops = kept;
                        if (constant != 0) {
                            compose_ops.push_back(Constant(constant));
                        }
                        if (auto composed = TryBitwiseCompose(Expr::Kind::kXor, compose_ops)) {
                            RecordZeroMask(*composed, xor_zero);
                            return *composed;
                        }
                    }
                    // Fold pairwise using exact ring identity `a ^ b = a + b - 2 * (a & b)`.
                    Poly acc = std::move(kept[0]);
                    for (size_t i = 1; i < kept.size(); ++i) {
                        Poly both = AndOr(Expr::Kind::kAnd, { acc, kept[i] });
                        AddInto(acc, kept[i]);
                        AddInto(acc, Multiply(Constant(2), both), /*negate=*/true);
                        if (acc.size() > limits_.max_terms) {
                            failed_ = true;
                            return {};
                        }
                    }
                    if (constant != 0) {
                        Poly both = AndOr(Expr::Kind::kAnd, { acc, Constant(constant) });
                        AddInto(acc, Constant(constant));
                        AddInto(acc, Multiply(Constant(2), both), /*negate=*/true);
                    }
                    if (acc.size() > limits_.max_terms) {
                        failed_ = true;
                        return {};
                    }
                    RecordZeroMask(acc, xor_zero);
                    return acc;
                }
                return Intern(Expr::Kind::kXor, constant, std::move(kept));
            }

            // `a & b & ... & constant` or `a | b | ... | constant`: flattened,
            // constants folded, duplicates dropped.
            Poly AndOr(Expr::Kind kind, const std::vector< Poly > &raw, bool allow_compose = true) {
                DepthGuard guard(*this);
                if (!guard.ok) {
                    return {};
                }
                const bool is_and = kind == Expr::Kind::kAnd;
                uint64_t constant = is_and ? mask_ : 0;
                std::vector< Poly > operands;
                std::vector< Poly > work(raw.begin(), raw.end());
                while (!work.empty()) {
                    Poly poly = std::move(work.back());
                    work.pop_back();
                    if (const auto value = ConstantOf(poly)) {
                        constant = is_and ? (constant & *value) : (constant | *value);
                        continue;
                    }
                    if (const auto atom = SingleAtom(poly, kind)) {
                        constant = is_and ? (constant & atoms_[*atom].constant)
                                          : (constant | atoms_[*atom].constant);
                        for (const auto &operand : atoms_[*atom].operands) {
                            operands.push_back(operand);
                        }
                        continue;
                    }
                    operands.push_back(std::move(poly));
                }
                // The absorbing constant decides it whatever the operands are.
                if (constant == (is_and ? 0 : mask_)) {
                    return Constant(constant);
                }
                std::vector< std::string > printed;
                printed.reserve(operands.size());
                for (const auto &operand : operands) {
                    printed.push_back(Serialize(operand));
                }
                SortOperands(operands, printed);
                std::vector< Poly > kept;
                for (size_t i = 0; i < operands.size(); ++i) {
                    if (i > 0 && printed[i] == printed[i - 1]) {
                        continue; // a & a == a, a | a == a
                    }
                    kept.push_back(std::move(operands[i]));
                }
                if (kept.empty()) {
                    return Constant(constant);
                }
                if (kept.size() == 1 && constant == (is_and ? mask_ : 0)) {
                    return std::move(kept[0]);
                }
                // Exact disjoint-zero short-circuit for `AND`: if every bit position is
                // guaranteed 0 in at least one operand (or the constant mask), the AND is 0.
                // Conversely, if every bit cleared by `constant` is already known 0 in a
                // single operand, drop the redundant mask (`X & M == X`).
                if (is_and) {
                    if (kept.size() == 1 && constant != mask_) {
                        const uint64_t o = KnownOneMask(kept[0]);
                        if (o != 0) {
                            const uint64_t fixed_ones = constant & o;
                            const uint64_t rem_mask   = constant & ((~o) & mask_);
                            Poly base                 = kept[0];
                            AddInto(base, Constant(o), /*negate=*/true);
                            Poly res = rem_mask == 0
                                ? Poly{}
                                : AndOr(Expr::Kind::kAnd, { std::move(base), Constant(rem_mask) }, allow_compose);
                            if (fixed_ones != 0) {
                                AddInto(res, Constant(fixed_ones));
                            }
                            return res;
                        }
                        const uint64_t z       = KnownZeroMask(kept[0]);
                        const uint64_t cleared = (~constant) & mask_;
                        if ((cleared & ~z) == 0) {
                            return std::move(kept[0]);
                        }
                        const uint64_t live = (~z) & mask_;
                        const uint64_t eff  = constant & live;
                        if (eff == 0) {
                            return Constant(0);
                        }
                        constant = eff;
                        if (expand_mba_) {
                            if (const auto shr_id = SingleAtom(kept[0], Expr::Kind::kShr)) {
                                const uint64_t inv_live = live & ~eff;
                                // Lower-width complement split on `Shr`: when `inv_live` has strictly
                                // smaller bit-width than `eff` (e.g., `0xFFFF` vs `0x07FF0000`),
                                // rewrite `Y & eff == Y - (Y & inv_live)` to expose `mod 2^(s + hi)`
                                // reduction on the lower mask.
                                if (inv_live != 0 && std::bit_width(inv_live) < std::bit_width(eff)) {
                                    Poly sub = AndOr(Expr::Kind::kAnd, { kept[0], Constant(inv_live) }, false);
                                    Poly out = kept[0];
                                    AddInto(out, sub, /*negate=*/true);
                                    if (out.size() > limits_.max_terms) {
                                        failed_ = true;
                                        return {};
                                    }
                                    RecordZeroMask(out, ((~eff) & mask_) | z);
                                    return out;
                                }
                                // Exact shift-mask factor & modulo reduction:
                                // `((2^g * P') >>_u s) & M == ((P' mod 2^(s - g + hi)) >>_u (s - g)) & M`
                                // whenever `s + hi <= bitwidth_`, where `hi = bit_width(M)`.
                                const uint32_t s       = static_cast< uint32_t >(atoms_[*shr_id].constant);
                                const uint32_t hi_bits = static_cast< uint32_t >(std::bit_width(eff));
                                if (s > 0 && hi_bits > 0 && s + hi_bits <= bitwidth_
                                    && atoms_[*shr_id].operands.size() == 1)
                                {
                                    const Poly &inner = atoms_[*shr_id].operands[0];
                                    uint64_t all_c    = 0;
                                    for (const auto &[_, coeff] : inner) {
                                        all_c |= coeff;
                                    }
                                    const uint32_t g =
                                        all_c == 0
                                            ? s
                                            : std::min< uint32_t >(s, static_cast< uint32_t >(std::countr_zero(all_c)));
                                    const uint32_t s_new    = s - g;
                                    const uint32_t mod_bits = s_new + hi_bits;
                                    const uint64_t mod_mask = Bitmask(mod_bits);
                                    Poly reduced;
                                    for (const auto &[m, coeff] : inner) {
                                        const uint64_t c_new = (coeff >> g) & mod_mask;
                                        if (c_new != 0) {
                                            reduced.emplace(m, c_new);
                                        }
                                    }
                                    if (g > 0 || reduced != inner) {
                                        Poly shifted =
                                            s_new == 0 ? std::move(reduced) : MakeShr(std::move(reduced), s_new);
                                        return AndOr(Expr::Kind::kAnd, { std::move(shifted), Constant(eff) }, false);
                                    }
                                }
                            }
                            // Exact `Z / 2^k Z` ring homomorphism under contiguous low-bit mask `eff = 2^k - 1`:
                            // strips redundant inner `& M_inner` masks that preserve all low `k` bits
                            // (`((X & 0xFFFFFFFF) + C) & 0xFFFFFFFF == (X + C) & 0xFFFFFFFF`) and reduces
                            // large non-bitwise coefficients modulo `2^k`.
                            if (eff >= 0xFFULL && (eff & (eff + 1)) == 0 && eff != mask_) {
                                const uint64_t half = uint64_t{ 1 } << (bitwidth_ - 1);
                                bool needs_ring_mod = false;
                                for (const auto &[m, coeff] : kept[0]) {
                                    if (!m.empty()) {
                                        const uint64_t mag = coeff < half ? coeff : ModNeg(coeff, bitwidth_);
                                        if (mag > 64 && (coeff & ~eff) != 0) {
                                            needs_ring_mod = true;
                                            break;
                                        }
                                        for (const uint32_t aid : m) {
                                            const Atom &a = atoms_[aid];
                                            if (a.kind == Expr::Kind::kAnd && a.constant != mask_
                                                && (a.constant & eff) == eff)
                                            {
                                                needs_ring_mod = true;
                                                break;
                                            }
                                        }
                                        if (needs_ring_mod) {
                                            break;
                                        }
                                    } else if (coeff != mask_ && (coeff & ~eff) != 0) {
                                        needs_ring_mod = true;
                                        break;
                                    }
                                }
                                if (needs_ring_mod) {
                                    Poly reduced;
                                    for (const auto &[m, coeff] : kept[0]) {
                                        const uint64_t c_mod = coeff & eff;
                                        if (c_mod == 0) {
                                            continue;
                                        }
                                        Poly term = Constant(c_mod);
                                        for (const uint32_t aid : m) {
                                            const Atom &a = atoms_[aid];
                                            if (a.kind == Expr::Kind::kAnd && a.constant != mask_
                                                && (a.constant & eff) == eff)
                                            {
                                                Poly unmasked = a.operands.size() == 1
                                                    ? a.operands[0]
                                                    : AndOr(Expr::Kind::kAnd, a.operands, false);
                                                term = Multiply(term, unmasked);
                                            } else {
                                                term = Multiply(term, AtomPoly(aid));
                                            }
                                            if (failed_) {
                                                return {};
                                            }
                                        }
                                        AddInto(reduced, term);
                                        if (reduced.size() > limits_.max_terms) {
                                            failed_ = true;
                                            return {};
                                        }
                                    }
                                    if (reduced != kept[0]) {
                                        return AndOr(Expr::Kind::kAnd, { std::move(reduced), Constant(eff) }, false);
                                    }
                                }
                            }
                        }
                    }
                    uint64_t zero_union = (~constant) & mask_;
                    for (const auto &op : kept) {
                        zero_union |= KnownZeroMask(op);
                        if (zero_union == mask_) {
                            return Constant(0);
                        }
                    }
                    // `M & (-cmp) == M * cmp` for any comparison atom `cmp in {0, 1}`.
                    if (expand_mba_ && kept.size() == 1 && kept[0].size() == 1) {
                        const auto &[m, coeff] = *kept[0].begin();
                        if (m.size() == 1 && coeff == mask_ && IsComparison(atoms_[m[0]].kind)) {
                            return Multiply(Constant(constant), AtomPoly(m[0]));
                        }
                    }
                }
                // Low-k-bit masks and ORs on a polynomial with known residue `r_P (mod 2^k)`
                // become exact constants or integer deltas modulo `2^w` (both under residue
                // splitting and unconditionally when all non-constant terms are divisible by `2^k`).
                if (kept.size() == 1) {
                    const uint64_t active =
                        is_and ? std::min(constant, (~constant) & mask_) : constant;
                    uint32_t k = 0;
                    if (residue_bits_ > 0 && (active & ~residue_mask_) == 0) {
                        k = residue_bits_;
                    } else if (active > 0 && active < 16) {
                        k = 64U - static_cast< uint32_t >(std::countl_zero(active));
                    }
                    if (k > 0) {
                        const uint64_t kmask = Bitmask(k);
                        if (const auto r = PolyResidue(kept[0], k)) {
                            if (!is_and && (constant & ~kmask) == 0) {
                                const uint64_t delta = ModSub(*r | constant, *r, bitwidth_);
                                Poly out             = std::move(kept[0]);
                                AddInto(out, Constant(delta));
                                return out;
                            }
                            if (is_and && (constant & ~kmask) == 0) {
                                return Constant(*r & constant);
                            }
                            if (is_and && ((~constant & mask_) & ~kmask) == 0) {
                                const uint64_t delta = ModSub(*r & constant, *r, bitwidth_);
                                Poly out             = std::move(kept[0]);
                                AddInto(out, Constant(delta));
                                return out;
                            }
                        }
                    }
                }
                if (expand_mba_) {
                    if (allow_compose && kept.size() >= 2) {
                        if (auto composed = TryBitwiseCompose(kind, kept)) {
                            if (constant == (is_and ? mask_ : 0)) {
                                return *composed;
                            }
                            return AndOr(kind, { std::move(*composed), Constant(constant) },
                                         /*allow_compose=*/false);
                        }
                    }
                    if (!is_and) {
                        uint64_t or_zero = (~constant) & mask_;
                        for (const auto &op : kept) {
                            or_zero &= KnownZeroMask(op);
                        }
                        // Exact ring identity `a | b = a + b - (a & b)`.
                        Poly acc = std::move(kept[0]);
                        for (size_t i = 1; i < kept.size(); ++i) {
                            Poly both = AndOr(Expr::Kind::kAnd, { acc, kept[i] });
                            AddInto(acc, kept[i]);
                            AddInto(acc, both, /*negate=*/true);
                            if (acc.size() > limits_.max_terms) {
                                failed_ = true;
                                return {};
                            }
                        }
                        if (constant != 0) {
                            Poly both = AndOr(Expr::Kind::kAnd, { acc, Constant(constant) });
                            AddInto(acc, Constant(constant));
                            AddInto(acc, both, /*negate=*/true);
                        }
                        if (acc.size() > limits_.max_terms) {
                            failed_ = true;
                            return {};
                        }
                        ReduceHalvingCarry(acc);
                        ReduceScaledShifts(acc);
                        ReduceScaledAnds(acc);
                        RecordZeroMask(acc, or_zero);
                        return acc;
                    }
                    // For `AND` with a constant mask `M`, prefer the sparser mask between `M`
                    // and its complement within the operand's live (non-known-zero) bits:
                    // `X & M = X - (X & (live & ~M))`. For `kShr`, lower bit-width takes priority
                    // so `mod 2^(s + hi)` reduction stays canonical.
                    const uint64_t live =
                        kept.size() == 1 ? ((~KnownZeroMask(kept[0])) & mask_) : mask_;
                    const uint64_t inv      = live & ((~constant) & mask_);
                    const int pop_m         = std::popcount(constant);
                    const int pop_inv       = std::popcount(inv);
                    const bool is_shr_atom  = kept.size() == 1 && SingleAtom(kept[0], Expr::Kind::kShr).has_value();
                    const bool is_low_ring_mask =
                        kept.size() == 1 && constant >= 0xFFULL && (constant & (constant + 1)) == 0 && constant != mask_;
                    const bool prefer_inv   = inv != 0 && constant != live && !is_low_ring_mask
                        && (!is_shr_atom || std::bit_width(inv) <= std::bit_width(constant))
                        && (pop_m > pop_inv || (pop_m == pop_inv && constant > inv));
                    if (prefer_inv) {
                        uint64_t and_zero = (~constant) & mask_;
                        for (const auto &op : kept) {
                            and_zero |= KnownZeroMask(op);
                        }
                        Poly base = kept.size() == 1 ? kept[0] : AndOr(Expr::Kind::kAnd, kept);
                        std::vector< Poly > sub_ops = kept;
                        sub_ops.push_back(Constant(inv));
                        Poly sub = AndOr(Expr::Kind::kAnd, sub_ops);
                        AddInto(base, sub, /*negate=*/true);
                        if (base.size() > limits_.max_terms) {
                            failed_ = true;
                            return {};
                        }
                        RecordZeroMask(base, and_zero);
                        return base;
                    }
                    // Distribute `& constant` over a zero-carry bitwise polynomial (such as
                    // `a ^ b = a + b - 2*(a & b)`) so Poly-level `AndOr(kAnd, {P, M})` matches
                    // AST-level `NormalizeBitwiseSubtree` confluently.
                    if (kept.size() == 1 && constant != mask_ && kept[0].size() >= 2) {
                        std::vector< uint32_t > base_atoms;
                        std::vector< std::pair< uint32_t, int64_t > > terms;
                        int64_t bias = 0;
                        if (TryExtractBitwiseTruthTable(kept[0], base_atoms, terms, bias)) {
                            const size_t rows = size_t{ 1 } << base_atoms.size();
                            bool zero_carry   = true;
                            for (size_t b = 0; b < rows; ++b) {
                                int64_t sum = bias;
                                for (const auto &[subset, sc] : terms) {
                                    if ((b & subset) == subset) {
                                        sum += sc;
                                    }
                                }
                                if (sum != 0 && sum != 1) {
                                    zero_carry = false;
                                    break;
                                }
                            }
                            if (zero_carry) {
                                Poly dist = bias != 0 ? Constant(constant) : Poly{};
                                for (const auto &[monomial, coeff] : kept[0]) {
                                    if (monomial.empty()) {
                                        continue;
                                    }
                                    Poly masked = AndOr(
                                        Expr::Kind::kAnd, { AtomPoly(monomial[0]), Constant(constant) }, false
                                    );
                                    if (failed_) {
                                        return {};
                                    }
                                    AddInto(dist, coeff == 1 ? std::move(masked) : Multiply(Constant(coeff), masked));
                                    if (dist.size() > limits_.max_terms) {
                                        failed_ = true;
                                        return {};
                                    }
                                }
                                RecordZeroMask(dist, ((~constant) & mask_) | KnownZeroMask(kept[0]));
                                return dist;
                            }
                        }
                    }
                    // For `AND`: canonicalize `(~a) & b = b - (a & b)` when `a` is simpler
                    // than `~a`, so `((~a)&b) + (a&b) == b` folds.
                    for (size_t i = 0; i < kept.size(); ++i) {
                        Poly comp = Complement(kept[i]);
                        if (PrefersFirst(comp, kept[i])) {
                            std::vector< Poly > without = kept;
                            without.erase(without.begin() + static_cast< ptrdiff_t >(i));
                            if (constant != mask_) {
                                without.push_back(Constant(constant));
                            }
                            Poly rest = without.size() == 1 ? without[0]
                                                            : AndOr(Expr::Kind::kAnd, without);
                            without.push_back(std::move(comp));
                            Poly sub = AndOr(Expr::Kind::kAnd, without);
                            AddInto(rest, sub, /*negate=*/true);
                            if (rest.size() > limits_.max_terms) {
                                failed_ = true;
                                return {};
                            }
                            return rest;
                        }
                    }
                    // MSB shift invariance: `(X + 2^(w-1)) & 2^(w-1) == 2^(w-1) - (X & 2^(w-1))`.
                    // Runs AFTER complement canonicalization and verifies `flipped` remains in
                    // canonical polarity (`!PrefersFirst(~flipped, flipped)`), guaranteeing
                    // strict termination (no cycle with `(~a) & b` complement rewrite).
                    const uint64_t msb = uint64_t{ 1 } << (bitwidth_ - 1);
                    if (bitwidth_ >= 2 && kept.size() == 1 && constant == msb) {
                        const auto c_it = kept[0].find(Monomial{});
                        if (c_it != kept[0].end() && (c_it->second & msb) != 0) {
                            Poly flipped = kept[0];
                            AddInto(flipped, Constant(msb));
                            if (!PrefersFirst(Complement(flipped), flipped)) {
                                Poly sub = AndOr(Expr::Kind::kAnd, { std::move(flipped), Constant(msb) }, false);
                                Poly out = Constant(msb);
                                AddInto(out, sub, /*negate=*/true);
                                return out;
                            }
                        }
                    }
                }
                return Intern(kind, constant, std::move(kept));
            }

            // Exact per-bit Boolean Möbius canonicalizer for maximal pure-bitwise AST subtrees
            // (`kAnd`, `kOr`, `kXor`, `kNot`, `kConstant`) over <= 4 non-bitwise boundary atoms.
            // Evaluates the entire subtree bit-parallel across all `2^k <= 16` truth-table rows
            // (incorporating each boundary atom's `KnownZeroMask`), applies integer Möbius
            // inversion per bit position, and emits the unique canonical ring polynomial
            // `c_0 + sum_{S != {}} sum_{v != 0} v * (M_{S, v} & AND_{i in S} a_i)`.
            std::optional< Poly > NormalizeBitwiseSubtree(const Expr &expr, uint64_t extra_xor = 0) {
                if (!expand_mba_ || bitwidth_ < 2) {
                    return std::nullopt;
                }
                auto is_bw = [](Expr::Kind k) {
                    return k == Expr::Kind::kAnd || k == Expr::Kind::kOr || k == Expr::Kind::kXor
                        || k == Expr::Kind::kNot;
                };
                if (!is_bw(expr.kind)) {
                    return std::nullopt;
                }
                // Collect maximal bitwise subtree and non-bitwise boundary subexpressions.
                std::vector< const Expr * > leaves;
                size_t visited = 0;
                bool has_const_mask_or_multi = extra_xor != 0;
                std::function< bool(const Expr &) > collect = [&](const Expr &e) -> bool {
                    if (++visited > 96) {
                        return false;
                    }
                    if (e.kind == Expr::Kind::kConstant) {
                        has_const_mask_or_multi = true;
                        return true;
                    }
                    if (is_bw(e.kind)) {
                        for (const auto &ch : e.children) {
                            if (!collect(*ch)) {
                                return false;
                            }
                        }
                        return true;
                    }
                    leaves.push_back(&e);
                    return leaves.size() <= 16;
                };
                if (!collect(expr) || leaves.empty()) {
                    return std::nullopt;
                }
                // Only pay for truth-table canonicalization when there is a constant mask or
                // multi-op bitwise tree (avoid overhead on trivial `a ^ b` / `a & b` with no mask).
                if (!has_const_mask_or_multi && visited < 4) {
                    return std::nullopt;
                }
                // Normalize and deduplicate boundary leaves into `<= 4` canonical atoms.
                // Zero-carry bitwise polynomials (e.g. MBA `a + b - 2*(a & b)`) are decomposed
                // into their base atoms so nested bitwise MBA collapses identically to `TryBitwiseCompose`.
                struct LeafPlan
                {
                    bool is_const = false;
                    uint64_t const_val = 0;
                    bool is_tt = false;
                    size_t atom_idx = 0;
                    std::vector< size_t > tt_atoms;
                    std::vector< uint64_t > tt_rows;
                };
                std::vector< Poly > unique_polys;
                std::vector< std::string > unique_keys;
                std::vector< uint64_t > unique_zero;
                std::vector< uint64_t > unique_one;
                auto intern_atom = [&](Poly p) -> std::optional< size_t > {
                    std::string key = Serialize(p);
                    for (size_t i = 0; i < unique_keys.size(); ++i) {
                        if (unique_keys[i] == key) {
                            return i;
                        }
                    }
                    if (unique_polys.size() >= 4) {
                        return std::nullopt;
                    }
                    const size_t idx = unique_polys.size();
                    const uint64_t z = KnownZeroMask(p);
                    const uint64_t o = KnownOneMask(p);
                    unique_polys.push_back(std::move(p));
                    unique_keys.push_back(std::move(key));
                    unique_zero.push_back(z);
                    unique_one.push_back(o);
                    return idx;
                };
                std::unordered_map< const Expr *, LeafPlan > leaf_plans;
                for (const Expr *leaf : leaves) {
                    if (leaf_plans.contains(leaf)) {
                        continue;
                    }
                    Poly p = Normalize(*leaf);
                    if (failed_) {
                        return std::nullopt;
                    }
                    if (const auto c = ConstantOf(p)) {
                        leaf_plans.emplace(leaf, LeafPlan{ .is_const = true, .const_val = (*c) & mask_ });
                        continue;
                    }
                    bool expanded_tt = false;
                    if (p.size() >= 2) {
                        std::vector< uint32_t > base_atoms;
                        std::vector< std::pair< uint32_t, int64_t > > terms;
                        int64_t bias = 0;
                        if (TryExtractBitwiseTruthTable(p, base_atoms, terms, bias) && !base_atoms.empty()
                            && base_atoms.size() <= 4)
                        {
                            const size_t t_rows = size_t{ 1 } << base_atoms.size();
                            std::vector< uint64_t > tt(t_rows, 0);
                            bool zero_carry = true;
                            for (size_t b = 0; b < t_rows; ++b) {
                                int64_t sum = bias;
                                for (const auto &[subset, sc] : terms) {
                                    if ((b & subset) == subset) {
                                        sum += sc;
                                    }
                                }
                                if (sum != 0 && sum != 1) {
                                    zero_carry = false;
                                    break;
                                }
                                tt[b] = sum == 1 ? mask_ : 0ULL;
                            }
                            if (zero_carry) {
                                LeafPlan plan;
                                plan.is_tt   = true;
                                plan.tt_rows = std::move(tt);
                                for (const uint32_t aid : base_atoms) {
                                    auto aidx = intern_atom(AtomPoly(aid));
                                    if (!aidx) {
                                        return std::nullopt;
                                    }
                                    plan.tt_atoms.push_back(*aidx);
                                }
                                leaf_plans.emplace(leaf, std::move(plan));
                                expanded_tt = true;
                            }
                        }
                        if (!expanded_tt) {
                            // Per-bit masked Boolean polynomial leaf decomposition (e.g. `~A & ~B`
                            // with constant mask produced by `uavg_floor` / `TryPerBitBitwiseCompose`).
                            const uint64_t half = uint64_t{ 1 } << (bitwidth_ - 1);
                            struct MTerm
                            {
                                uint32_t subset = 0;
                                uint64_t mask   = 0;
                                int64_t sc      = 0;
                            };
                            std::vector< uint32_t > mbases;
                            std::vector< MTerm > mterms;
                            uint64_t cval = 0;
                            bool ok_pb    = true;
                            auto add_mbase = [&](uint32_t atom_id, uint32_t &subset) -> bool {
                                for (size_t i = 0; i < mbases.size(); ++i) {
                                    if (mbases[i] == atom_id) {
                                        subset |= uint32_t{ 1 } << i;
                                        return true;
                                    }
                                }
                                if (mbases.size() >= 4) {
                                    return false;
                                }
                                subset |= uint32_t{ 1 } << mbases.size();
                                mbases.push_back(atom_id);
                                return true;
                            };
                            for (const auto &[monomial, coeff] : p) {
                                if (monomial.empty()) {
                                    cval = coeff & mask_;
                                    continue;
                                }
                                if (monomial.size() != 1) {
                                    ok_pb = false;
                                    break;
                                }
                                int64_t sc = 0;
                                if (coeff < half) {
                                    if (coeff > 16) {
                                        ok_pb = false;
                                        break;
                                    }
                                    sc = static_cast< int64_t >(coeff);
                                } else {
                                    const uint64_t mag = (mask_ - coeff) + 1;
                                    if (mag > 16) {
                                        ok_pb = false;
                                        break;
                                    }
                                    sc = -static_cast< int64_t >(mag);
                                }
                                const uint32_t id = monomial[0];
                                const Atom &a     = atoms_[id];
                                uint32_t subset   = 0;
                                uint64_t tmask    = mask_;
                                bool decomp       = false;
                                if (a.kind == Expr::Kind::kAnd && !a.operands.empty()) {
                                    const size_t saved = mbases.size();
                                    decomp             = true;
                                    for (const auto &op : a.operands) {
                                        if (op.size() == 1 && op.begin()->second == 1 && op.begin()->first.size() == 1)
                                        {
                                            if (!add_mbase(op.begin()->first[0], subset)) {
                                                ok_pb = false;
                                                break;
                                            }
                                        } else {
                                            decomp = false;
                                            break;
                                        }
                                    }
                                    if (!ok_pb) {
                                        break;
                                    }
                                    if (decomp) {
                                        tmask = a.constant & mask_;
                                    } else {
                                        mbases.resize(saved);
                                        subset = 0;
                                    }
                                }
                                if (!decomp && !add_mbase(id, subset)) {
                                    ok_pb = false;
                                    break;
                                }
                                mterms.push_back(MTerm{ subset, tmask, sc });
                            }
                            if (ok_pb && !mbases.empty() && mbases.size() <= 4) {
                                const size_t t_rows = size_t{ 1 } << mbases.size();
                                std::vector< uint64_t > tt(t_rows, 0);
                                for (uint32_t bit = 0; bit < bitwidth_ && ok_pb; ++bit) {
                                    const uint64_t bmask = uint64_t{ 1 } << bit;
                                    const int64_t cbit   = (cval & bmask) != 0 ? 1 : 0;
                                    for (size_t r = 0; r < t_rows; ++r) {
                                        int64_t sum = cbit;
                                        for (const auto &t : mterms) {
                                            if ((t.mask & bmask) != 0 && (r & t.subset) == t.subset) {
                                                sum += t.sc;
                                            }
                                        }
                                        if (sum != 0 && sum != 1) {
                                            ok_pb = false;
                                            break;
                                        }
                                        if (sum == 1) {
                                            tt[r] |= bmask;
                                        }
                                    }
                                }
                                if (ok_pb) {
                                    LeafPlan plan;
                                    plan.is_tt   = true;
                                    plan.tt_rows = std::move(tt);
                                    for (const uint32_t aid : mbases) {
                                        auto aidx = intern_atom(AtomPoly(aid));
                                        if (!aidx) {
                                            return std::nullopt;
                                        }
                                        plan.tt_atoms.push_back(*aidx);
                                    }
                                    leaf_plans.emplace(leaf, std::move(plan));
                                    expanded_tt = true;
                                }
                            }
                        }
                    }
                    if (!expanded_tt) {
                        auto aidx = intern_atom(std::move(p));
                        if (!aidx) {
                            return std::nullopt;
                        }
                        leaf_plans.emplace(leaf, LeafPlan{ .atom_idx = *aidx });
                    }
                }
                // Sort unique atoms by serialized key so atom order is canonical.
                const size_t k = unique_polys.size();
                std::vector< size_t > perm(k);
                for (size_t i = 0; i < k; ++i) {
                    perm[i] = i;
                }
                std::sort(perm.begin(), perm.end(), [&](size_t a, size_t b) {
                    return unique_keys[a] < unique_keys[b];
                });
                std::vector< size_t > inv_perm(k);
                std::vector< Poly > atoms(k);
                std::vector< uint64_t > atom_one(k);
                std::vector< uint64_t > atom_unk(k);
                for (size_t i = 0; i < k; ++i) {
                    inv_perm[perm[i]] = i;
                    atoms[i]          = std::move(unique_polys[perm[i]]);
                    atom_one[i]       = unique_one[perm[i]];
                    atom_unk[i]       = (~(unique_zero[perm[i]] | unique_one[perm[i]])) & mask_;
                }
                const size_t rows = size_t{ 1 } << k;
                std::array< uint64_t, 16 > truth{};
                std::function< uint64_t(const Expr &, size_t) > eval_row =
                    [&](const Expr &e, size_t row) -> uint64_t {
                    switch (e.kind) {
                        case Expr::Kind::kConstant:
                            return e.constant_val & mask_;
                        case Expr::Kind::kNot:
                            return (~eval_row(*e.children[0], row)) & mask_;
                        case Expr::Kind::kAnd:
                            return (eval_row(*e.children[0], row) & eval_row(*e.children[1], row)) & mask_;
                        case Expr::Kind::kOr:
                            return (eval_row(*e.children[0], row) | eval_row(*e.children[1], row)) & mask_;
                        case Expr::Kind::kXor:
                            return (eval_row(*e.children[0], row) ^ eval_row(*e.children[1], row)) & mask_;
                        default: {
                            const LeafPlan &plan = leaf_plans.at(&e);
                            if (plan.is_const) {
                                return plan.const_val;
                            }
                            if (!plan.is_tt) {
                                const size_t ai = inv_perm[plan.atom_idx];
                                return ((row >> ai) & 1U) ? (atom_one[ai] | atom_unk[ai]) : atom_one[ai];
                            }
                            const size_t m = plan.tt_atoms.size();
                            std::array< uint64_t, 4 > vals{};
                            for (size_t i = 0; i < m; ++i) {
                                const size_t ai = inv_perm[plan.tt_atoms[i]];
                                vals[i] = ((row >> ai) & 1U) ? (atom_one[ai] | atom_unk[ai]) : atom_one[ai];
                            }
                            uint64_t out = 0;
                            for (size_t s = 0; s < plan.tt_rows.size(); ++s) {
                                if (plan.tt_rows[s] == 0) {
                                    continue;
                                }
                                uint64_t minterm = plan.tt_rows[s];
                                for (size_t i = 0; i < m; ++i) {
                                    minterm &= ((s >> i) & 1U) ? vals[i] : ((~vals[i]) & mask_);
                                }
                                out |= minterm;
                            }
                            return out & mask_;
                        }
                    }
                };
                uint64_t any_one = 0;
                for (size_t r = 0; r < rows; ++r) {
                    truth[r] = (eval_row(expr, r) ^ extra_xor) & mask_;
                    any_one |= truth[r];
                }
                const uint64_t res_zero = (~any_one) & mask_;
                // Exact per-bit integer Möbius inversion: for each subset `S != 0`, group
                // bit positions by their exact integer coefficient `mu_j[S] in [-8, +8]`.
                Poly result = Constant(truth[0]);
                for (size_t s = 1; s < rows; ++s) {
                    // Index `coeff + 8` into 17 buckets (`-8 .. +8`).
                    std::array< uint64_t, 17 > coeff_masks{};
                    for (uint32_t bit = 0; bit < bitwidth_; ++bit) {
                        int mu = 0;
                        // Enumerate all subsets `r` of `s`.
                        for (size_t r = s;; r = (r - 1) & s) {
                            const int bval = static_cast< int >((truth[r] >> bit) & 1ULL);
                            if (bval != 0) {
                                const int parity = std::popcount(s ^ r) & 1;
                                mu += parity ? -1 : 1;
                            }
                            if (r == 0) {
                                break;
                            }
                        }
                        if (mu != 0) {
                            coeff_masks[static_cast< size_t >(mu + 8)] |= (uint64_t{ 1 } << bit);
                        }
                    }
                    std::vector< Poly > conj;
                    conj.reserve(k);
                    for (size_t i = 0; i < k; ++i) {
                        if ((s & (size_t{ 1 } << i)) != 0) {
                            conj.push_back(atoms[i]);
                        }
                    }
                    for (int mu = -8; mu <= 8; ++mu) {
                        if (mu == 0) {
                            continue;
                        }
                        const uint64_t cmask = coeff_masks[static_cast< size_t >(mu + 8)] & mask_;
                        if (cmask == 0) {
                            continue;
                        }
                        std::vector< Poly > ops = conj;
                        if (cmask != mask_) {
                            ops.push_back(Constant(cmask));
                        }
                        Poly term = ops.size() == 1 ? std::move(ops[0])
                                                    : AndOr(Expr::Kind::kAnd, ops, /*allow_compose=*/false);
                        if (failed_) {
                            return std::nullopt;
                        }
                        const uint64_t c = mu > 0 ? (static_cast< uint64_t >(mu) & mask_)
                                                  : ModNeg(static_cast< uint64_t >(-mu) & mask_, bitwidth_);
                        AddInto(result, c == 1 ? term : Multiply(Constant(c), term));
                        if (result.size() > limits_.max_terms) {
                            failed_ = true;
                            return std::nullopt;
                        }
                    }
                }
                MergeDisjointMasks(result);
                ReduceHalvingCarry(result);
                ReduceScaledShifts(result);
                ReduceScaledAnds(result);
                RecordZeroMask(result, res_zero);
                return result;
            }

            // Fundamental zero-overflow halving normalizer for `(inner ^ extra_xor) >>_u amount`:
            //  1. `((A ^ B) >> 1) == ((A + B) >> 1) - (A & B)` whenever `A + B <= mask_` and
            //     `A + B` is provably even (eliminating the shift completely!).
            //  2. `((A + B + ((A ^ B) & 1)) >> 1) == (A | B) - ((A ^ B) >> 1)` (`uavg_ceil`)
            //     whenever `A + B + 1 <= mask_`.
            Poly NormalizeShrExpr(const Expr &inner, uint64_t amount, uint64_t extra_xor) {
                DepthGuard guard(*this);
                if (!guard.ok) {
                    return {};
                }
                if (expand_mba_ && amount == 1 && bitwidth_ >= 2) {
                    // Case 1: XOR-halving with zero-overflow even sum `A + B = 2 * Q`.
                    if (inner.kind == Expr::Kind::kXor || extra_xor != 0) {
                        std::vector< const Expr * > xor_terms;
                        uint64_t xor_c = extra_xor & mask_;
                        std::vector< const Expr * > stack{ &inner };
                        while (!stack.empty() && xor_terms.size() <= 6) {
                            const Expr *cur = stack.back();
                            stack.pop_back();
                            if (cur->kind == Expr::Kind::kXor && cur->children.size() == 2) {
                                stack.push_back(cur->children[1].get());
                                stack.push_back(cur->children[0].get());
                            } else if (cur->kind == Expr::Kind::kConstant) {
                                xor_c ^= (cur->constant_val & mask_);
                            } else {
                                xor_terms.push_back(cur);
                            }
                        }
                        if (xor_terms.size() >= 2 && xor_terms.size() <= 4 && stack.empty()) {
                            std::vector< Poly > norm_t;
                            norm_t.reserve(xor_terms.size());
                            for (const Expr *t : xor_terms) {
                                norm_t.push_back(Normalize(*t));
                                if (failed_) {
                                    return {};
                                }
                            }
                            for (size_t i = 0; i < norm_t.size(); ++i) {
                                const Poly &pa = norm_t[i];
                                Poly pb;
                                if (xor_terms.size() == 2 && xor_c != 0) {
                                    const Expr *other = xor_terms[1 - i];
                                    if (auto bw = NormalizeBitwiseSubtree(*other, xor_c)) {
                                        pb = std::move(*bw);
                                    } else {
                                        pb = Xor({ norm_t[1 - i], Constant(xor_c) });
                                    }
                                } else {
                                    std::vector< Poly > rest;
                                    rest.reserve(norm_t.size());
                                    for (size_t j = 0; j < norm_t.size(); ++j) {
                                        if (j != i) {
                                            rest.push_back(norm_t[j]);
                                        }
                                    }
                                    if (xor_c != 0) {
                                        rest.push_back(Constant(xor_c));
                                    }
                                    pb = rest.size() == 1 ? std::move(rest[0]) : Xor(rest);
                                }
                                if (failed_) {
                                    return {};
                                }
                                const uint64_t max_a = (~KnownZeroMask(pa)) & mask_;
                                const uint64_t max_b = (~KnownZeroMask(pb)) & mask_;
                                if (static_cast< __uint128_t >(max_a) + static_cast< __uint128_t >(max_b)
                                    <= static_cast< __uint128_t >(mask_))
                                {
                                    Poly sum = pa;
                                    AddInto(sum, pb);
                                    bool all_even = true;
                                    for (const auto &[_, coeff] : sum) {
                                        if ((coeff & 1ULL) != 0) {
                                            all_even = false;
                                            break;
                                        }
                                    }
                                    if (all_even) {
                                        const uint64_t sum_max = max_a + max_b;
                                        RecordZeroMask(sum, HighZerosForMax(sum_max));
                                        Poly half = MakeShr(std::move(sum), 1);
                                        Poly both = AndOr(Expr::Kind::kAnd, { pa, pb });
                                        AddInto(half, both, /*negate=*/true);
                                        const uint64_t res_z = (uint64_t{ 1 } << (bitwidth_ - 1))
                                            | ((KnownZeroMask(pa) & KnownZeroMask(pb)) >> 1);
                                        RecordZeroMask(half, res_z);
                                        return half;
                                    }
                                }
                            }
                        }
                    }
                    // Case 2: Zero-overflow `uavg_ceil`: `((A + B + ((A ^ B) & 1)) >> 1) == (A | B) - ((A ^ B) >> 1)`.
                    if (extra_xor == 0 && inner.kind == Expr::Kind::kAdd) {
                        std::vector< const Expr * > add_terms;
                        std::vector< const Expr * > stack{ &inner };
                        while (!stack.empty() && add_terms.size() <= 4) {
                            const Expr *cur = stack.back();
                            stack.pop_back();
                            if (cur->kind == Expr::Kind::kAdd && cur->children.size() == 2) {
                                stack.push_back(cur->children[1].get());
                                stack.push_back(cur->children[0].get());
                            } else {
                                add_terms.push_back(cur);
                            }
                        }
                        if (add_terms.size() == 3 && stack.empty()) {
                            std::vector< Poly > norm_a;
                            norm_a.reserve(3);
                            for (const Expr *t : add_terms) {
                                norm_a.push_back(Normalize(*t));
                                if (failed_) {
                                    return {};
                                }
                            }
                            for (size_t c_idx = 0; c_idx < 3; ++c_idx) {
                                const Poly &pa = norm_a[(c_idx + 1) % 3];
                                const Poly &pb = norm_a[(c_idx + 2) % 3];
                                const Poly &pc = norm_a[c_idx];
                                const uint64_t max_a = (~KnownZeroMask(pa)) & mask_;
                                const uint64_t max_b = (~KnownZeroMask(pb)) & mask_;
                                if (static_cast< __uint128_t >(max_a) + static_cast< __uint128_t >(max_b) + 1
                                    > static_cast< __uint128_t >(mask_))
                                {
                                    continue;
                                }
                                Poly x_ab = Xor({ pa, pb });
                                Poly lsb  = AndOr(Expr::Kind::kAnd, { x_ab, Constant(1) }, false);
                                if (pc == lsb) {
                                    Poly res = AndOr(Expr::Kind::kOr, { pa, pb });
                                    AddInto(res, MakeShr(std::move(x_ab), 1), /*negate=*/true);
                                    const uint64_t res_z = (uint64_t{ 1 } << (bitwidth_ - 1))
                                        | HighZerosForMax((max_a + max_b + 1) >> 1);
                                    RecordZeroMask(res, res_z);
                                    return res;
                                }
                            }
                        }
                    }
                }
                Poly operand = Normalize(inner);
                if (extra_xor != 0) {
                    operand = Xor({ std::move(operand), Constant(extra_xor) });
                }
                return MakeShr(std::move(operand), amount);
            }

            Poly Normalize(const Expr &expr) {
                DepthGuard guard(*this);
                if (!guard.ok) {
                    return {};
                }
                if (++nodes_ > limits_.max_nodes) {
                    failed_ = true;
                    return {};
                }
                switch (expr.kind) {
                    case Expr::Kind::kConstant:
                        return Constant(expr.constant_val);
                    case Expr::Kind::kVariable: {
                        if (residue_bits_ > 0 && residue_values_ != nullptr) {
                            if (const auto it = residue_values_->find(expr.var_index); it != residue_values_->end()) {
                                Poly q = Intern(Expr::Kind::kVariable, 0, {}, expr.var_index);
                                Poly scaled =
                                    residue_bits_ >= bitwidth_
                                        ? Poly{}
                                        : Multiply(Constant(uint64_t{ 1 } << residue_bits_), q);
                                AddInto(scaled, Constant(it->second));
                                return scaled;
                            }
                        }
                        return Intern(Expr::Kind::kVariable, 0, {}, expr.var_index);
                    }
                    case Expr::Kind::kAdd: {
                        const Poly lhs = Normalize(*expr.children[0]);
                        const Poly rhs = Normalize(*expr.children[1]);
                        const uint64_t max_l = (~KnownZeroMask(lhs)) & mask_;
                        const uint64_t max_r = (~KnownZeroMask(rhs)) & mask_;
                        Poly result = lhs;
                        AddInto(result, rhs);
                        if (static_cast< __uint128_t >(max_l) + static_cast< __uint128_t >(max_r)
                            <= static_cast< __uint128_t >(mask_))
                        {
                            RecordZeroMask(result, HighZerosForMax(max_l + max_r));
                        }
                        if (expand_mba_) {
                            MergeDisjointMasks(result);
                            ReduceHalvingCarry(result);
                            ReduceUnitOffsetShr(result);
                            ReduceScaledShifts(result);
                            ReduceScaledAnds(result);
                        }
                        return result;
                    }
                    case Expr::Kind::kMul: {
                        const Poly lhs = Normalize(*expr.children[0]);
                        const Poly rhs = Normalize(*expr.children[1]);
                        const uint64_t max_l = (~KnownZeroMask(lhs)) & mask_;
                        const uint64_t max_r = (~KnownZeroMask(rhs)) & mask_;
                        Poly result    = Multiply(lhs, rhs);
                        const __uint128_t prod =
                            static_cast< __uint128_t >(max_l) * static_cast< __uint128_t >(max_r);
                        if (prod <= static_cast< __uint128_t >(mask_)) {
                            RecordZeroMask(result, HighZerosForMax(static_cast< uint64_t >(prod)));
                        }
                        if (expand_mba_) {
                            MergeDisjointMasks(result);
                            ReduceHalvingCarry(result);
                            ReduceScaledShifts(result);
                            ReduceScaledAnds(result);
                        }
                        return result;
                    }
                    case Expr::Kind::kNeg:
                        return Negate(Normalize(*expr.children[0]));
                    case Expr::Kind::kNot:
                        return Complement(Normalize(*expr.children[0]));
                    case Expr::Kind::kXor: {
                        // Universal shift-XOR identity: `(X >>_u s) ^ C == (X ^ (C << s)) >>_u s`
                        // whenever the top `s` bits of `C` are zero.
                        for (size_t side = 0; side < 2; ++side) {
                            const Expr &a = *expr.children[side];
                            const Expr &b = *expr.children[1 - side];
                            if (a.kind == Expr::Kind::kShr && b.kind == Expr::Kind::kConstant
                                && a.constant_val > 0 && a.constant_val < bitwidth_)
                            {
                                const uint64_t c = b.constant_val & mask_;
                                const uint32_t s = static_cast< uint32_t >(a.constant_val);
                                if ((c >> (bitwidth_ - s)) == 0) {
                                    return NormalizeShrExpr(*a.children[0], s, (c << s) & mask_);
                                }
                            }
                        }
                        if (auto bw = NormalizeBitwiseSubtree(expr)) {
                            return std::move(*bw);
                        }
                        return Xor({ Normalize(*expr.children[0]), Normalize(*expr.children[1]) });
                    }
                    case Expr::Kind::kAnd:
                    case Expr::Kind::kOr:
                        if (auto bw = NormalizeBitwiseSubtree(expr)) {
                            return std::move(*bw);
                        }
                        return AndOr(
                            expr.kind, { Normalize(*expr.children[0]), Normalize(*expr.children[1]) }
                        );
                    case Expr::Kind::kShr: {
                        return NormalizeShrExpr(*expr.children[0], expr.constant_val, 0);
                    }
                    case Expr::Kind::kCmpEq: {
                        if (const auto found = cases_->find(&expr); found != cases_->end()) {
                            return Constant(found->second);
                        }
                        Poly lhs = Normalize(*expr.children[0]);
                        Poly rhs = Normalize(*expr.children[1]);
                        return MakeCmpEq(std::move(lhs), std::move(rhs));
                    }
                    case Expr::Kind::kCmpUlt:
                    case Expr::Kind::kCmpSlt: {
                        if (const auto found = cases_->find(&expr); found != cases_->end()) {
                            return Constant(found->second);
                        }
                        Poly lhs = Normalize(*expr.children[0]);
                        Poly rhs = Normalize(*expr.children[1]);
                        const auto a = ConstantOf(lhs);
                        const auto b = ConstantOf(rhs);
                        if (a && b) {
                            const uint64_t value = expr.kind == Expr::Kind::kCmpUlt
                                ? ModCmpUlt(*a, *b, bitwidth_)
                                : ModCmpSlt(*a, *b, bitwidth_);
                            return Constant(value);
                        }
                        if (expr.kind == Expr::Kind::kCmpSlt && b && *b == 0 && bitwidth_ >= 1) {
                            const uint64_t msb = uint64_t{ 1 } << (bitwidth_ - 1);
                            if ((KnownZeroMask(lhs) & msb) != 0) {
                                return Constant(0);
                            }
                        }
                        std::vector< Poly > operands;
                        operands.push_back(std::move(lhs));
                        operands.push_back(std::move(rhs));
                        return Intern(expr.kind, 0, std::move(operands));
                    }
                }
                failed_ = true;
                return {};
            }

            uint32_t bitwidth_;
            uint64_t mask_;
            RingProofLimits limits_;
            bool expand_mba_ = false;
            uint32_t residue_bits_ = 0;
            uint64_t residue_mask_ = 0;
            const std::unordered_map< uint32_t, uint64_t > *residue_values_ = nullptr;
            const std::unordered_map< const Expr *, uint64_t > *cases_ = nullptr;
            bool failed_    = false;
            size_t nodes_   = 0;
            uint32_t depth_ = 0;
            std::unordered_map< std::string, uint32_t > ids_;
            std::vector< Atom > atoms_;
            std::unordered_map< std::string, uint64_t > poly_zero_;
        };

        // Check whether two normalized polynomials agree identically as functions on Z/2^w
        // (either identical formal polynomials, cancelling disjoint constant-mask sums, or
        // univariate null polynomial via falling-factorial Kempner/Singmaster criterion).
        bool PolysAgreeMod2W(const Poly &lhs, const Poly &rhs, uint32_t bitwidth, Normalizer *norm = nullptr) {
            if (lhs == rhs) {
                return true;
            }
            // Compute diff = lhs - rhs.
            Poly diff = lhs;
            for (const auto &[m, c] : rhs) {
                const uint64_t neg = ModNeg(c, bitwidth);
                auto [it, ins]     = diff.try_emplace(m, neg);
                if (!ins) {
                    it->second = ModAdd(it->second, neg, bitwidth);
                    if (it->second == 0) {
                        diff.erase(it);
                    }
                }
            }
            if (norm != nullptr && !diff.empty()) {
                if (!norm->ReduceDiff(diff)) {
                    return false;
                }
            }
            if (diff.empty()) {
                return true;
            }
            // Univariate check: all non-empty monomials must use a single atom ID and degree <= 66.
            std::optional< uint32_t > atom_id;
            size_t max_deg = 0;
            for (const auto &[m, _] : diff) {
                if (m.size() > 66) {
                    return false;
                }
                for (const uint32_t id : m) {
                    if (!atom_id) {
                        atom_id = id;
                    } else if (*atom_id != id) {
                        return false;
                    }
                }
                max_deg = std::max(max_deg, m.size());
            }
            if (!atom_id || max_deg < 2) {
                return false;
            }
            std::vector< uint64_t > coeffs(max_deg + 1, 0);
            for (const auto &[m, c] : diff) {
                coeffs[m.size()] = c;
            }
            // A univariate polynomial `P(x)` of degree `d` over `Z/2^w` vanishes identically
            // on `Z/2^w` iff `P(0) == P(1) == ... == P(d) == 0 (mod 2^w)` (equivalently all
            // integer forward differences `Delta^i P(0) == 0 (mod 2^w)`, since
            // `P(X) = sum_{i=0}^d Delta^i P(0) * C(X, i)` holds identically in `Z[X]` and
            // `C(n, i)` is an integer for every `n in Z`).
            const uint64_t mask = Bitmask(bitwidth);
            for (size_t x = 0; x <= max_deg; ++x) {
                uint64_t acc = 0;
                for (size_t d = max_deg + 1; d-- > 0;) {
                    acc = (acc * x + coeffs[d]) & mask;
                }
                if (acc != 0) {
                    return false;
                }
            }
            return true;
        }

        // Pure-bitwise word-parallel proof: when both `lhs` and `rhs` use only bitwise ops
        // (`&`, `|`, `^`, `~`, variables, constants) over <= 6 variables, testing all `2^v <= 64`
        // all-0/all-1 lane patterns proves equivalence across ALL `2^(w*v)` inputs bit-for-bit.
        bool CollectPureBitwiseVars(const Expr &e, std::vector< uint32_t > &vars) {
            switch (e.kind) {
                case Expr::Kind::kConstant:
                    return true;
                case Expr::Kind::kVariable:
                    if (std::find(vars.begin(), vars.end(), e.var_index) == vars.end()) {
                        vars.push_back(e.var_index);
                    }
                    return vars.size() <= 6;
                case Expr::Kind::kAnd:
                case Expr::Kind::kOr:
                case Expr::Kind::kXor:
                case Expr::Kind::kNot:
                    for (const auto &c : e.children) {
                        if (!CollectPureBitwiseVars(*c, vars)) {
                            return false;
                        }
                    }
                    return true;
                default:
                    return false;
            }
        }

        uint64_t EvalBitwise(const Expr &e, const std::vector< uint64_t > &values, uint64_t mask) {
            switch (e.kind) {
                case Expr::Kind::kConstant:
                    return e.constant_val & mask;
                case Expr::Kind::kVariable:
                    return values[e.var_index] & mask;
                case Expr::Kind::kAnd:
                    return (EvalBitwise(*e.children[0], values, mask) & EvalBitwise(*e.children[1], values, mask)) & mask;
                case Expr::Kind::kOr:
                    return (EvalBitwise(*e.children[0], values, mask) | EvalBitwise(*e.children[1], values, mask)) & mask;
                case Expr::Kind::kXor:
                    return (EvalBitwise(*e.children[0], values, mask) ^ EvalBitwise(*e.children[1], values, mask)) & mask;
                case Expr::Kind::kNot:
                    return (~EvalBitwise(*e.children[0], values, mask)) & mask;
                default:
                    return 0;
            }
        }

        bool ProvePureBitwise(const Expr &lhs, const Expr &rhs, uint32_t bitwidth) {
            std::vector< uint32_t > vars;
            if (!CollectPureBitwiseVars(lhs, vars) || !CollectPureBitwiseVars(rhs, vars)) {
                return false;
            }
            uint32_t max_var = 0;
            for (const uint32_t v : vars) {
                max_var = std::max(max_var, v);
            }
            if (max_var >= 64) {
                return false;
            }
            const uint64_t mask = Bitmask(bitwidth);
            std::vector< uint64_t > values(max_var + 1, 0);
            const size_t total = size_t{ 1 } << vars.size();
            for (size_t row = 0; row < total; ++row) {
                for (size_t i = 0; i < vars.size(); ++i) {
                    values[vars[i]] = ((row >> i) & 1) ? mask : 0;
                }
                if (EvalBitwise(lhs, values, mask) != EvalBitwise(rhs, values, mask)) {
                    return false;
                }
            }
            return true;
        }

        // Collect required low-k-bit residue split width `k` (1..4) if every bitwise op in
        // `lhs` and `rhs` has a constant operand whose active mask fits inside `k` low bits.
        bool AnalyzeResidueSplit(
            const Expr &e, uint32_t bitwidth, std::vector< uint32_t > &vars, uint32_t &needed_k
        ) {
            const uint64_t mask = Bitmask(bitwidth);
            switch (e.kind) {
                case Expr::Kind::kConstant:
                    return true;
                case Expr::Kind::kVariable:
                    if (std::find(vars.begin(), vars.end(), e.var_index) == vars.end()) {
                        vars.push_back(e.var_index);
                    }
                    return vars.size() <= 4;
                case Expr::Kind::kAdd:
                case Expr::Kind::kMul:
                case Expr::Kind::kNeg:
                case Expr::Kind::kNot:
                    for (const auto &c : e.children) {
                        if (!AnalyzeResidueSplit(*c, bitwidth, vars, needed_k)) {
                            return false;
                        }
                    }
                    return true;
                case Expr::Kind::kXor:
                case Expr::Kind::kOr:
                case Expr::Kind::kAnd: {
                    if (e.children.size() != 2) {
                        return false;
                    }
                    const Expr *const_child = nullptr;
                    const Expr *other_child = nullptr;
                    if (e.children[0]->kind == Expr::Kind::kConstant) {
                        const_child = e.children[0].get();
                        other_child = e.children[1].get();
                    } else if (e.children[1]->kind == Expr::Kind::kConstant) {
                        const_child = e.children[1].get();
                        other_child = e.children[0].get();
                    } else {
                        return false;
                    }
                    uint64_t active = const_child->constant_val & mask;
                    if (e.kind == Expr::Kind::kAnd) {
                        const uint64_t cleared = (~active) & mask;
                        // Either keeps only low bits (`active < 16`) or clears only low bits (`cleared < 16`).
                        active = std::min(active, cleared);
                    }
                    if (active >= 16) {
                        return false;
                    }
                    if (active != 0) {
                        needed_k = std::max< uint32_t >(needed_k, 64U - static_cast< uint32_t >(std::countl_zero(active)));
                    }
                    return AnalyzeResidueSplit(*other_child, bitwidth, vars, needed_k);
                }
                default:
                    return false;
            }
        }

        bool ProveByResidueSplit(
            const Expr &lhs, const Expr &rhs, uint32_t bitwidth, const RingProofLimits &limits
        ) {
            std::vector< uint32_t > vars;
            uint32_t k = 0;
            if (!AnalyzeResidueSplit(lhs, bitwidth, vars, k) || !AnalyzeResidueSplit(rhs, bitwidth, vars, k)) {
                return false;
            }
            if (k == 0 || k > 4 || vars.empty() || k * vars.size() > 6 || k >= bitwidth) {
                return false;
            }
            const size_t total = size_t{ 1 } << (k * vars.size());
            const uint64_t rmask = Bitmask(k);
            static const std::unordered_map< const Expr *, uint64_t > kNoCases;
            std::unordered_map< uint32_t, uint64_t > residues;
            for (size_t idx = 0; idx < total; ++idx) {
                residues.clear();
                for (size_t i = 0; i < vars.size(); ++i) {
                    residues[vars[i]] = (idx >> (i * k)) & rmask;
                }
                Normalizer norm(bitwidth, limits, /*expand_mba=*/false, k, &residues);
                const auto left = norm.Run(lhs, kNoCases);
                if (!left) {
                    return false;
                }
                const auto right = norm.Run(rhs, kNoCases);
                if (!right || !PolysAgreeMod2W(*left, *right, bitwidth, &norm)) {
                    return false;
                }
            }
            return true;
        }

        // Collect variables and check if `lhs`/`rhs` contain a low-bit (1- or 2-bit) constant
        // bitwise mask/OR/XOR alongside general MBA operations (for Tier 3b combined MBA +
        // residue splitting).
        bool CollectMBAResidueSplitInfo(
            const Expr &e, uint32_t bitwidth, std::vector< uint32_t > &vars, uint32_t &low_k
        ) {
            const uint64_t mask = Bitmask(bitwidth);
            switch (e.kind) {
                case Expr::Kind::kConstant:
                    return true;
                case Expr::Kind::kVariable:
                    if (std::find(vars.begin(), vars.end(), e.var_index) == vars.end()) {
                        vars.push_back(e.var_index);
                    }
                    return vars.size() <= 3;
                case Expr::Kind::kAdd:
                case Expr::Kind::kMul:
                case Expr::Kind::kNeg:
                case Expr::Kind::kNot:
                    for (const auto &c : e.children) {
                        if (!CollectMBAResidueSplitInfo(*c, bitwidth, vars, low_k)) {
                            return false;
                        }
                    }
                    return true;
                case Expr::Kind::kAnd:
                case Expr::Kind::kOr:
                case Expr::Kind::kXor: {
                    if (e.children.size() == 2) {
                        const Expr *cc = e.children[0]->kind == Expr::Kind::kConstant ? e.children[0].get()
                                       : e.children[1]->kind == Expr::Kind::kConstant ? e.children[1].get()
                                                                                      : nullptr;
                        if (cc != nullptr) {
                            uint64_t active = cc->constant_val & mask;
                            if (e.kind == Expr::Kind::kAnd) {
                                active = std::min(active, (~active) & mask);
                            }
                            if (active > 0 && active <= 3) {
                                const uint32_t bits =
                                    64U - static_cast< uint32_t >(std::countl_zero(active));
                                low_k = std::max(low_k, bits);
                            }
                        }
                    }
                    for (const auto &c : e.children) {
                        if (!CollectMBAResidueSplitInfo(*c, bitwidth, vars, low_k)) {
                            return false;
                        }
                    }
                    return true;
                }
                default:
                    return false;
            }
        }

        bool ProveByMBAResidueSplit(
            const Expr &lhs, const Expr &rhs, uint32_t bitwidth, const RingProofLimits &limits
        ) {
            std::vector< uint32_t > vars;
            uint32_t k = 0;
            if (!CollectMBAResidueSplitInfo(lhs, bitwidth, vars, k)
                || !CollectMBAResidueSplitInfo(rhs, bitwidth, vars, k))
            {
                return false;
            }
            if (k == 0 || k > 2 || vars.empty() || k * vars.size() > 4 || k >= bitwidth) {
                return false;
            }
            const size_t total = size_t{ 1 } << (k * vars.size());
            const uint64_t rmask = Bitmask(k);
            static const std::unordered_map< const Expr *, uint64_t > kNoCases;
            std::unordered_map< uint32_t, uint64_t > residues;
            for (size_t idx = 0; idx < total; ++idx) {
                residues.clear();
                for (size_t i = 0; i < vars.size(); ++i) {
                    residues[vars[i]] = (idx >> (i * k)) & rmask;
                }
                Normalizer norm(bitwidth, limits, /*expand_mba=*/true, k, &residues);
                const auto left = norm.Run(lhs, kNoCases);
                if (!left) {
                    return false;
                }
                const auto right = norm.Run(rhs, kNoCases);
                if (!right || !PolysAgreeMod2W(*left, *right, bitwidth, &norm)) {
                    return false;
                }
            }
            return true;
        }

        // Every comparison under `expr` that does not fold, by its normal
        // form (`ComparisonKey`): the same comparison, however it is written,
        // is split on once.
        void CollectComparisons(
            const Expr &expr, Normalizer &normalizer, std::unordered_map< std::string, uint32_t > &index,
            std::vector< std::pair< const Expr *, uint32_t > > &nodes,
            std::vector< std::optional< Normalizer::ComparisonInfo > > &infos
        ) {
            if (IsComparison(expr.kind)) {
                if (auto key = normalizer.ComparisonKey(expr)) {
                    const auto [slot, inserted] =
                        index.try_emplace(std::move(*key), static_cast< uint32_t >(index.size()));
                    if (inserted) {
                        infos.push_back(normalizer.AnalyzeComparison(expr));
                    }
                    nodes.emplace_back(&expr, slot->second);
                }
            }
            for (const auto &child : expr.children) {
                CollectComparisons(*child, normalizer, index, nodes, infos);
            }
        }

        // Sound mutual-exclusion and order-axiom pruning for Tier 4 comparison case
        // assignments over total orders (`==`, `<u`, `<s`). Returns true if the truth
        // assignment `bits` is mathematically unsatisfiable and can be skipped.
        bool IsImpossibleComparisonAssignment(
            uint64_t bits, const std::vector< std::optional< Normalizer::ComparisonInfo > > &infos,
            uint32_t bitwidth
        ) {
            const size_t n = infos.size();
            const auto val = [&](size_t i) { return ((bits >> i) & 1ULL) != 0; };
            auto to_signed = [&](uint64_t v) -> int64_t {
                const uint64_t mask = Bitmask(bitwidth);
                v &= mask;
                if (bitwidth < 64 && (v & (uint64_t{ 1 } << (bitwidth - 1))) != 0) {
                    v |= ~mask;
                }
                return static_cast< int64_t >(v);
            };
            // Pairwise mutual-exclusion & constant-threshold monotonicity checks.
            for (size_t i = 0; i < n; ++i) {
                if (!infos[i]) {
                    continue;
                }
                const auto &a = *infos[i];
                for (size_t j = i + 1; j < n; ++j) {
                    if (!infos[j]) {
                        continue;
                    }
                    const auto &b = *infos[j];
                    const bool same_pair = a.lhs_key == b.lhs_key && a.rhs_key == b.rhs_key;
                    const bool swap_pair = a.lhs_key == b.rhs_key && a.rhs_key == b.lhs_key;
                    if (same_pair || swap_pair) {
                        // Mutually exclusive: (x == y), (x < y), (y < x) for same signedness.
                        if (val(i) && val(j)) {
                            if (a.kind == Expr::Kind::kCmpEq || b.kind == Expr::Kind::kCmpEq) {
                                // `x == y` contradicts any strict `<` on `{x, y}`.
                                if (a.kind != b.kind) {
                                    return true;
                                }
                            } else if (a.kind == b.kind && swap_pair) {
                                // `(x < y) && (y < x)` is impossible.
                                return true;
                            }
                        }
                    }
                    // Same LHS compared against two distinct constants: `x op c1` vs `x op c2`.
                    if (a.lhs_key == b.lhs_key && a.rhs_const && b.rhs_const
                        && *a.rhs_const != *b.rhs_const)
                    {
                        const uint64_t c1 = *a.rhs_const;
                        const uint64_t c2 = *b.rhs_const;
                        if (a.kind == Expr::Kind::kCmpEq && b.kind == Expr::Kind::kCmpEq
                            && val(i) && val(j))
                        {
                            return true;
                        }
                        if (a.kind == Expr::Kind::kCmpUlt && b.kind == Expr::Kind::kCmpUlt) {
                            if (c1 < c2 && val(i) && !val(j)) {
                                return true;
                            }
                            if (c2 < c1 && val(j) && !val(i)) {
                                return true;
                            }
                        }
                        if (a.kind == Expr::Kind::kCmpSlt && b.kind == Expr::Kind::kCmpSlt) {
                            const int64_t s1 = to_signed(c1);
                            const int64_t s2 = to_signed(c2);
                            if (s1 < s2 && val(i) && !val(j)) {
                                return true;
                            }
                            if (s2 < s1 && val(j) && !val(i)) {
                                return true;
                            }
                        }
                        if (a.kind == Expr::Kind::kCmpEq && b.kind == Expr::Kind::kCmpUlt && val(i)) {
                            if ((c1 < c2) != val(j)) {
                                return true;
                            }
                        }
                        if (b.kind == Expr::Kind::kCmpEq && a.kind == Expr::Kind::kCmpUlt && val(j)) {
                            if ((c2 < c1) != val(i)) {
                                return true;
                            }
                        }
                        if (a.kind == Expr::Kind::kCmpEq && b.kind == Expr::Kind::kCmpSlt && val(i)) {
                            if ((to_signed(c1) < to_signed(c2)) != val(j)) {
                                return true;
                            }
                        }
                        if (b.kind == Expr::Kind::kCmpEq && a.kind == Expr::Kind::kCmpSlt && val(j)) {
                            if ((to_signed(c2) < to_signed(c1)) != val(i)) {
                                return true;
                            }
                        }
                    }
                }
            }
            // Trichotomy: if all three of `(x == y)`, `(x < y)`, `(y < x)` are present,
            // at least one MUST be true.
            for (size_t i = 0; i < n; ++i) {
                if (!infos[i] || infos[i]->kind != Expr::Kind::kCmpEq || val(i)) {
                    continue;
                }
                const auto &eq = *infos[i];
                for (const Expr::Kind ord : { Expr::Kind::kCmpUlt, Expr::Kind::kCmpSlt }) {
                    bool saw_lt = false;
                    bool saw_gt = false;
                    for (size_t j = 0; j < n; ++j) {
                        if (!infos[j] || infos[j]->kind != ord || val(j)) {
                            continue;
                        }
                        if (infos[j]->lhs_key == eq.lhs_key && infos[j]->rhs_key == eq.rhs_key) {
                            saw_lt = true;
                        } else if (infos[j]->lhs_key == eq.rhs_key && infos[j]->rhs_key == eq.lhs_key) {
                            saw_gt = true;
                        }
                    }
                    if (saw_lt && saw_gt) {
                        return true;
                    }
                }
            }
            return false;
        }

    } // namespace

    bool ProveEqualByRingNormalForm(
        const Expr &lhs, const Expr &rhs, uint32_t bitwidth, const RingProofLimits &limits
    ) {
        if (bitwidth == 0 || bitwidth > 64) {
            return false;
        }
        // Tier 0: pure bitwise equivalence over <= 6 variables (exact word-parallel truth table).
        if (ProvePureBitwise(lhs, rhs, bitwidth)) {
            return true;
        }
        Normalizer normalizer(bitwidth, limits);
        const auto agree = [&](Normalizer &norm, const std::unordered_map< const Expr *, uint64_t > &cases) {
            const auto left = norm.Run(lhs, cases);
            if (!left) {
                return false;
            }
            const auto right = norm.Run(rhs, cases);
            return right && PolysAgreeMod2W(*left, *right, bitwidth, &norm);
        };

        // Tier 1: standard ring normal form + falling-factorial univariate null-poly check.
        const std::unordered_map< const Expr *, uint64_t > none;
        if (agree(normalizer, none)) {
            return true;
        }

        // Tighter internal limits for MBA expansion tiers so hopeless multi-variable
        // blowups fail fast (< 0.1 ms) instead of churning through 4096-term products.
        RingProofLimits mba_limits = limits;
        mba_limits.max_terms       = std::min< size_t >(limits.max_terms, 512);
        mba_limits.max_nodes       = std::min< size_t >(limits.max_nodes, 32768);

        // Tier 2: low-k-bit residue split (proves coupled affine-product + low-bit mask MBAs
        // such as `((0x55555555*x + c1)^1) + ((0x55555556*x + c2)|3) == 0xAAAAAAAB*x + c3` in <0.01ms).
        if (ProveByResidueSplit(lhs, rhs, bitwidth, mba_limits)) {
            return true;
        }

        // Tier 3: bounded linear-MBA ring expansion (`a|b = a+b-(a&b)`, `a^b = a+b-2(a&b)`,
        // `(~a)&b = b-(a&b)`, `a&M = a-(a&~M)` when MSB(M)=1, plus disjoint-mask reduction).
        {
            Normalizer mba_norm(bitwidth, mba_limits, /*expand_mba=*/true);
            if (agree(mba_norm, none)) {
                return true;
            }
        }

        // Tier 3b: combined linear-MBA expansion + low-bit residue split (proves MBAs mixing
        // arbitrary constant bitmasks with low-bit masks/ORs/XORs such as `((...)|1)` in <0.02ms).
        if (ProveByMBAResidueSplit(lhs, rhs, bitwidth, mba_limits)) {
            return true;
        }

        // Tier 4: comparison case split (standard + linear-MBA expansion per case),
        // skipping unsatisfiable assignments via total-order mutual exclusion.
        std::unordered_map< std::string, uint32_t > index;
        std::vector< std::pair< const Expr *, uint32_t > > nodes;
        std::vector< std::optional< Normalizer::ComparisonInfo > > infos;
        CollectComparisons(lhs, normalizer, index, nodes, infos);
        CollectComparisons(rhs, normalizer, index, nodes, infos);
        if (index.empty() || index.size() > limits.max_comparisons || index.size() >= 64) {
            return false;
        }
        const uint64_t cases = uint64_t{ 1 } << index.size();
        std::unordered_map< const Expr *, uint64_t > assignment;
        for (uint64_t bits = 0; bits < cases; ++bits) {
            if (IsImpossibleComparisonAssignment(bits, infos, bitwidth)) {
                continue;
            }
            assignment.clear();
            for (const auto &[node, which] : nodes) {
                assignment[node] = (bits >> which) & 1;
            }
            if (agree(normalizer, assignment)) {
                continue;
            }
            Normalizer mba_norm(bitwidth, mba_limits, /*expand_mba=*/true);
            if (!agree(mba_norm, assignment)) {
                return false;
            }
        }
        return true;
    }

} // namespace cobra
