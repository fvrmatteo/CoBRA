#include "cobra/verify/Sweep.h"

#include "cobra/core/Expr.h"
#include "cobra/core/RingProof.h"

#include <algorithm>
#include <map>
#include <optional>
#include <random>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>

namespace cobra {

    namespace {

        using bitwuzla::Kind;
        using bitwuzla::Term;
        using Clock = std::chrono::steady_clock;

        constexpr unsigned kRandomSamples      = 64;
        constexpr unsigned kScratch            = kRandomSamples; // one cone, at chosen inputs
        constexpr unsigned kFirstCounterexample = kRandomSamples + 1;
        constexpr unsigned kMaxCounterexamples = 64;
        constexpr size_t kMaxSupport           = 3;
        constexpr size_t kMaxSynthesisCone     = 4096;
        constexpr auto kGeneralizedBudget      = std::chrono::milliseconds(10);
        constexpr auto kLinearBudget           = std::chrono::milliseconds(20);

        uint64_t Mask(unsigned width) {
            return width >= 64 ? ~uint64_t{ 0 } : (uint64_t{ 1 } << width) - 1;
        }

        int64_t SignExtend(uint64_t value, unsigned width) {
            if (width == 0 || width >= 64) {
                return static_cast< int64_t >(value);
            }
            return static_cast< int64_t >(value << (64 - width)) >> (64 - width);
        }

        class LemmaTerminator final : public bitwuzla::Terminator
        {
          public:
            LemmaTerminator(
                Clock::time_point deadline, const std::atomic< bool > *stop,
                const std::atomic< bool > *cancel = nullptr
            )
                : deadline_(deadline), stop_(stop), cancel_(cancel) {}

            bool terminate() override {
                return (stop_ != nullptr && stop_->load(std::memory_order_relaxed))
                    || (cancel_ != nullptr && cancel_->load(std::memory_order_relaxed))
                    || Clock::now() >= deadline_;
            }

          private:
            Clock::time_point deadline_;
            const std::atomic< bool > *stop_;
            const std::atomic< bool > *cancel_;
        };

        struct Node
        {
            Term term;
            std::vector< uint32_t > children;
            unsigned width   = 0;     // 0: Boolean
            bool variable    = false; // a free constant
            bool simulated   = false; // its values below are meaningful
        };

        class Sweeper
        {
          public:
            Sweeper(bitwuzla::TermManager &terms, const SweepSettings &settings, SweepCounters &counters)
                : terms_(terms), settings_(settings), counters_(counters) {}

            std::vector< Term > Run(const std::vector< Term > &assertions) {
                for (const auto &assertion : assertions) {
                    Collect(assertion);
                }
                Simulate();

                // Index every `bvlshr(arg, 1)` (width >= 2) by `(width, arg_signature)` so
                // arithmetic-shift-by-1 terms `bvlshr(P - Q, 1)` / `bvlshr(P + Q, 1)` can
                // discover a sibling `bvlshr(P ^ Q, 1)` (or `bvlshr(~(P ^ Q), 1)`) in O(1).
                shift1_nodes_.clear();
                shift1_by_arg_.clear();
                for (uint32_t i = 0; i < nodes_.size(); ++i) {
                    const Node &n = nodes_[i];
                    if (n.simulated && n.width >= 2 && n.term.kind() == Kind::BV_SHR
                        && n.children.size() == 2 && nodes_[n.children[1]].term.is_value()
                        && ValueOf(nodes_[n.children[1]].term, n.width) == 1)
                    {
                        shift1_nodes_.push_back(i);
                        const uint32_t arg_idx = n.children[0];
                        shift1_by_arg_[SignatureHash(arg_idx, n.width)].push_back(i);
                    }
                }

                rebuilt_.resize(nodes_.size());
                std::unordered_map< uint64_t, std::vector< uint32_t > > classes;
                classes.reserve(nodes_.size());
                bool sweeping = true;
                for (uint32_t i = 0; i < nodes_.size(); ++i) {
                    const Node &node = nodes_[i];
                    if (sweeping && Stopped()) {
                        sweeping = false;
                    }
                    rebuilt_[i] = Rebuilt(i, sweeping);
                    if (!node.simulated) {
                        continue;
                    }
                    auto &members = classes[SignatureHash(i, node.width)];
                    if (node.variable || node.term.is_value()) {
                        members.push_back(i);
                        continue;
                    }
                    if (!sweeping) {
                        continue;
                    }

                    // Exact carry/borrow shift cancellation when a sibling `bvlshr(P ^ Q, 1)`
                    // exists at the same bitwidth (proved via exact identities over Z).
                    if (shift1_nodes_.size() >= 2 && node.width >= 2) {
                        if (auto rewritten = TryRewriteShift1(i)) {
                            rebuilt_[i] = *rewritten;
                            ++counters_.lemmas;
                            ++counters_.synthesized;
                            ++counters_.proved;
                            members.push_back(i);
                            continue;
                        }
                    }

                    std::optional< Term > candidate;
                    bool synthesized = false;
                    bool linear      = false;
                    bool from_class  = false;
                    if (IsConstant(i)) {
                        candidate = node.width == 0
                            ? (values_[i][0] != 0 ? terms_.mk_true() : terms_.mk_false())
                            : terms_.mk_bv_value_uint64(terms_.mk_bv_sort(node.width), values_[i][0]);
                    } else {
                        for (uint32_t member : members) {
                            if (nodes_[member].width == node.width && AgreeOnAllSamples(i, member)) {
                                candidate  = rebuilt_[member];
                                from_class = true;
                                break;
                            }
                        }
                        if (!candidate) {
                            members.push_back(i);
                            candidate = Synthesize(i);
                            if (!candidate) {
                                candidate = SynthesizeLinear(i);
                                linear    = candidate.has_value();
                            }
                            synthesized = candidate.has_value();
                        }
                    }
                    if (!candidate) {
                        continue;
                    }
                    if (candidate->id() == rebuilt_[i].id()) {
                        continue;
                    }

                    ++counters_.lemmas;
                    if (synthesized) {
                        ++counters_.synthesized;
                    }
                    auto answer = Prove(rebuilt_[i], *candidate, linear);
                    if (answer == bitwuzla::Result::UNKNOWN && from_class) {
                        if (auto lin = SynthesizeLinear(i); lin && lin->id() != rebuilt_[i].id()) {
                            ++counters_.lemmas;
                            ++counters_.synthesized;
                            const auto lin_ans = Prove(rebuilt_[i], *lin, true);
                            if (lin_ans == bitwuzla::Result::UNSAT) {
                                candidate = std::move(lin);
                                answer    = lin_ans;
                            }
                        }
                    }
                    if (answer == bitwuzla::Result::UNSAT) {
                        ++counters_.proved;
                        rebuilt_[i] = *candidate;
                    } else if (answer == bitwuzla::Result::SAT) {
                        ++counters_.refuted;
                        if (std::find(members.begin(), members.end(), i) == members.end()) {
                            members.push_back(i);
                        }
                    }
                }

                std::vector< Term > result;
                result.reserve(assertions.size());
                for (const auto &assertion : assertions) {
                    result.push_back(rebuilt_[index_.at(assertion.id())]);
                }
                return result;
            }

            // `SimulateTerm`: the simulation alone, with nothing asked.
            std::optional< std::vector< uint64_t > > Values(const Term &term) {
                Collect(term);
                Simulate();
                const uint32_t i = index_.at(term.id());
                if (!nodes_[i].simulated) {
                    return std::nullopt;
                }
                return std::vector< uint64_t >(values_[i].begin(), values_[i].begin() + kRandomSamples);
            }

            // `EvaluateTerm`: the node table filled from given inputs rather
            // than drawn ones. Every node under the root is needed - nothing is
            // evaluated lazily - so one the sweep cannot evaluate settles it.
            std::optional< std::vector< uint64_t > >
            Values(const Term &term, const std::vector< std::unordered_map< uint64_t, uint64_t > > &inputs) {
                Collect(term);
                values_.assign(nodes_.size(), std::vector< uint64_t >(inputs.size(), 0));
                for (uint32_t i = 0; i < nodes_.size(); ++i) {
                    Node &node     = nodes_[i];
                    node.simulated = Simulable(node);
                    for (uint32_t child : node.children) {
                        node.simulated = node.simulated && nodes_[child].simulated;
                    }
                    if (!node.simulated) {
                        return std::nullopt;
                    }
                    if (node.term.is_value()) {
                        std::fill(values_[i].begin(), values_[i].end(), ValueOf(node.term, node.width));
                        continue;
                    }
                    for (size_t slot = 0; slot < inputs.size(); ++slot) {
                        if (!node.variable) {
                            values_[i][slot] = Evaluate(i, static_cast< unsigned >(slot));
                            continue;
                        }
                        const auto found = inputs[slot].find(node.term.id());
                        if (found == inputs[slot].end()) {
                            return std::nullopt;
                        }
                        values_[i][slot] = found->second & (node.width == 0 ? 1 : Mask(node.width));
                    }
                }
                return values_[index_.at(term.id())];
            }

          private:
            bool Stopped() const {
                return (settings_.stop != nullptr && settings_.stop->load(std::memory_order_relaxed))
                    || (settings_.cancel != nullptr && settings_.cancel->load(std::memory_order_relaxed))
                    || Clock::now() >= settings_.deadline;
            }

            // Every subterm once, children before parents.
            void Collect(const Term &root) {
                std::vector< std::pair< Term, bool > > stack{ { root, false } };
                while (!stack.empty()) {
                    auto [term, expanded] = stack.back();
                    stack.pop_back();
                    if (index_.count(term.id()) != 0) {
                        continue;
                    }
                    const auto children = term.children();
                    if (!expanded) {
                        stack.emplace_back(term, true);
                        for (auto child = children.rbegin(); child != children.rend(); ++child) {
                            if (index_.count(child->id()) == 0) {
                                stack.emplace_back(*child, false);
                            }
                        }
                        continue;
                    }
                    Node node;
                    node.term     = term;
                    node.variable = term.is_const();
                    node.children.reserve(children.size());
                    for (const auto &child : children) {
                        node.children.push_back(index_.at(child.id()));
                    }
                    const auto sort = term.sort();
                    if (sort.is_bool()) {
                        node.width = 0;
                    } else if (sort.is_bv() && sort.bv_size() <= 64) {
                        node.width = static_cast< unsigned >(sort.bv_size());
                    } else {
                        node.width = 65; // never simulated
                    }
                    index_.emplace(term.id(), static_cast< uint32_t >(nodes_.size()));
                    nodes_.push_back(std::move(node));
                }
            }

            static uint64_t HashValues(const std::vector< uint64_t > &vals, unsigned width) {
                uint64_t h = 0xCBF29CE484222325ULL ^ static_cast< uint64_t >(width);
                for (unsigned slot = 0; slot < kRandomSamples; ++slot) {
                    h = (h ^ vals[slot]) * 0x100000001B3ULL;
                }
                return h;
            }

            uint64_t SignatureHash(uint32_t i, unsigned width) const {
                return HashValues(values_[i], width);
            }

            bool AgreeOnAllSamples(uint32_t a, uint32_t b) const {
                const auto &va = values_[a];
                const auto &vb = values_[b];
                for (unsigned slot = 0; slot < kRandomSamples; ++slot) {
                    if (va[slot] != vb[slot]) {
                        return false;
                    }
                }
                return AgreeOnCounterexamples(a, b);
            }

            bool IsConstant(uint32_t i) const {
                const auto &values = values_[i];
                for (size_t slot = 1; slot < values.size(); ++slot) {
                    if (slot != kScratch && values[slot] != values[0]) {
                        return false;
                    }
                }
                return true;
            }

            bool AgreeOnCounterexamples(uint32_t a, uint32_t b) const {
                for (unsigned slot = kFirstCounterexample; slot < values_[a].size(); ++slot) {
                    if (values_[a][slot] != values_[b][slot]) {
                        return false;
                    }
                }
                return true;
            }

            uint64_t Sample(unsigned width, unsigned slot) {
                if (width == 0) {
                    return random_() & 1;
                }
                const uint64_t mask = Mask(width);
                switch (slot) {
                    case 0:
                        return 0;
                    case 1:
                        return mask;
                    case 2:
                        return 1;
                    case 3:
                        return mask >> 1;
                    case 4:
                        return ((mask >> 1) + 1) & mask;
                    default:
                        break;
                }
                return slot < 16 ? random_() & 0xff & mask : random_() & mask;
            }

            // Whether `Evaluate` knows the operator of `node`.
            static bool Simulable(const Node &node) {
                if (node.width > 64) {
                    return false;
                }
                if (node.variable || node.term.is_value()) {
                    return true;
                }
                switch (node.term.kind()) {
                    case Kind::NOT:
                    case Kind::AND:
                    case Kind::OR:
                    case Kind::XOR:
                    case Kind::IMPLIES:
                    case Kind::BV_NOT:
                    case Kind::BV_AND:
                    case Kind::BV_OR:
                    case Kind::BV_XOR:
                    case Kind::BV_XNOR:
                    case Kind::BV_NAND:
                    case Kind::BV_NOR:
                    case Kind::BV_ADD:
                    case Kind::BV_MUL:
                    case Kind::BV_SUB:
                    case Kind::BV_NEG:
                    case Kind::BV_INC:
                    case Kind::BV_DEC:
                    case Kind::BV_UDIV:
                    case Kind::BV_UREM:
                    case Kind::BV_SHL:
                    case Kind::BV_SHR:
                    case Kind::BV_ASHR:
                    case Kind::BV_CONCAT:
                    case Kind::BV_EXTRACT:
                    case Kind::BV_ZERO_EXTEND:
                    case Kind::BV_SIGN_EXTEND:
                    case Kind::EQUAL:
                    case Kind::DISTINCT:
                    case Kind::ITE:
                    case Kind::BV_ULT:
                    case Kind::BV_ULE:
                    case Kind::BV_UGT:
                    case Kind::BV_UGE:
                    case Kind::BV_SLT:
                    case Kind::BV_SLE:
                    case Kind::BV_SGT:
                    case Kind::BV_SGE:
                        return true;
                    default:
                        return false;
                }
            }

            // One operator applied to its operands' values (`widths` are theirs;
            // 0 is Boolean). What the node table and the check of a synthesized
            // candidate both evaluate with.
            static uint64_t Apply(
                const Term &term, unsigned w, const std::vector< uint64_t > &v, const std::vector< unsigned > &cw
            ) {
                const uint64_t m = w == 0 ? 1 : Mask(w);
                switch (term.kind()) {
                    case Kind::NOT:
                        return v[0] ^ 1;
                    case Kind::BV_NOT:
                        return ~v[0] & m;
                    case Kind::AND:
                    case Kind::BV_AND: {
                        uint64_t r = m;
                        for (size_t k = 0; k < v.size(); ++k) {
                            r &= v[k];
                        }
                        return r;
                    }
                    case Kind::OR:
                    case Kind::BV_OR: {
                        uint64_t r = 0;
                        for (size_t k = 0; k < v.size(); ++k) {
                            r |= v[k];
                        }
                        return r;
                    }
                    case Kind::XOR:
                    case Kind::BV_XOR: {
                        uint64_t r = 0;
                        for (size_t k = 0; k < v.size(); ++k) {
                            r ^= v[k];
                        }
                        return r;
                    }
                    case Kind::IMPLIES:
                        return (v[0] ^ 1) | v[1];
                    case Kind::BV_XNOR:
                        return ~(v[0] ^ v[1]) & m;
                    case Kind::BV_NAND:
                        return ~(v[0] & v[1]) & m;
                    case Kind::BV_NOR:
                        return ~(v[0] | v[1]) & m;
                    case Kind::BV_ADD: {
                        uint64_t r = 0;
                        for (size_t k = 0; k < v.size(); ++k) {
                            r += v[k];
                        }
                        return r & m;
                    }
                    case Kind::BV_MUL: {
                        uint64_t r = 1;
                        for (size_t k = 0; k < v.size(); ++k) {
                            r *= v[k];
                        }
                        return r & m;
                    }
                    case Kind::BV_SUB:
                        return (v[0] - v[1]) & m;
                    case Kind::BV_NEG:
                        return (0 - v[0]) & m;
                    case Kind::BV_INC:
                        return (v[0] + 1) & m;
                    case Kind::BV_DEC:
                        return (v[0] - 1) & m;
                    case Kind::BV_UDIV:
                        return v[1] == 0 ? m : v[0] / v[1];
                    case Kind::BV_UREM:
                        return v[1] == 0 ? v[0] : v[0] % v[1];
                    case Kind::BV_SHL:
                        return v[1] >= w ? 0 : (v[0] << v[1]) & m;
                    case Kind::BV_SHR:
                        return v[1] >= w ? 0 : v[0] >> v[1];
                    case Kind::BV_ASHR: {
                        const uint64_t amount = v[1] >= w ? w - 1 : v[1];
                        return static_cast< uint64_t >(SignExtend(v[0], w) >> amount) & m;
                    }
                    case Kind::BV_CONCAT: {
                        uint64_t r = 0;
                        for (size_t k = 0; k < v.size(); ++k) {
                            r = (cw[k] >= 64 ? 0 : r << cw[k]) | v[k];
                        }
                        return r & m;
                    }
                    case Kind::BV_EXTRACT:
                        return (v[0] >> term.indices()[1]) & m;
                    case Kind::BV_ZERO_EXTEND:
                        return v[0];
                    case Kind::BV_SIGN_EXTEND:
                        return static_cast< uint64_t >(SignExtend(v[0], cw[0])) & m;
                    case Kind::EQUAL:
                        return v[0] == v[1] ? 1 : 0;
                    case Kind::DISTINCT:
                        return v[0] != v[1] ? 1 : 0;
                    case Kind::ITE:
                        return v[0] != 0 ? v[1] : v[2];
                    case Kind::BV_ULT:
                        return v[0] < v[1] ? 1 : 0;
                    case Kind::BV_ULE:
                        return v[0] <= v[1] ? 1 : 0;
                    case Kind::BV_UGT:
                        return v[0] > v[1] ? 1 : 0;
                    case Kind::BV_UGE:
                        return v[0] >= v[1] ? 1 : 0;
                    case Kind::BV_SLT:
                        return SignExtend(v[0], cw[0]) < SignExtend(v[1], cw[1]) ? 1 : 0;
                    case Kind::BV_SLE:
                        return SignExtend(v[0], cw[0]) <= SignExtend(v[1], cw[1]) ? 1 : 0;
                    case Kind::BV_SGT:
                        return SignExtend(v[0], cw[0]) > SignExtend(v[1], cw[1]) ? 1 : 0;
                    case Kind::BV_SGE:
                        return SignExtend(v[0], cw[0]) >= SignExtend(v[1], cw[1]) ? 1 : 0;
                    default:
                        return 0;
                }
            }

            // Called once per node and input, so the operand lists are reused
            // rather than allocated each time.
            uint64_t Evaluate(uint32_t i, unsigned slot) const {
                const Node &node = nodes_[i];
                operands_.clear();
                widths_.clear();
                for (uint32_t child : node.children) {
                    operands_.push_back(values_[child][slot]);
                    widths_.push_back(nodes_[child].width);
                }
                return Apply(node.term, node.width, operands_, widths_);
            }

            static uint64_t ValueOf(const Term &value, unsigned width) {
                if (width == 0) {
                    return value.is_true() ? 1 : 0;
                }
                return std::stoull(value.value< std::string >(2), nullptr, 2);
            }

            void Simulate() {
                values_.assign(nodes_.size(), std::vector< uint64_t >(kRandomSamples + 1, 0));
                for (uint32_t i = 0; i < nodes_.size(); ++i) {
                    Node &node    = nodes_[i];
                    node.simulated = Simulable(node);
                    for (uint32_t child : node.children) {
                        node.simulated = node.simulated && nodes_[child].simulated;
                    }
                    if (!node.simulated) {
                        continue;
                    }
                    if (node.term.is_value()) {
                        std::fill(values_[i].begin(), values_[i].end(), ValueOf(node.term, node.width));
                        continue;
                    }
                    for (unsigned slot = 0; slot < kRandomSamples; ++slot) {
                        values_[i][slot] = node.variable ? Sample(node.width, slot) : Evaluate(i, slot);
                    }
                }
            }

            // A model that told a candidate from its subterm apart, added to the
            // inputs so that it tells apart every other pair it separates
            // without asking the solver.
            void AddCounterexample(bitwuzla::Bitwuzla &solver) {
                std::vector< uint64_t > model(nodes_.size(), 0);
                try {
                    for (uint32_t i = 0; i < nodes_.size(); ++i) {
                        if (nodes_[i].variable && nodes_[i].simulated) {
                            model[i] = ValueOf(solver.get_value(nodes_[i].term), nodes_[i].width);
                        }
                    }
                } catch (...) {
                    return;
                }
                const unsigned slot = static_cast< unsigned >(values_.front().size());
                for (uint32_t i = 0; i < nodes_.size(); ++i) {
                    const Node &node = nodes_[i];
                    uint64_t value   = 0;
                    if (node.simulated) {
                        if (node.term.is_value()) {
                            value = values_[i][0];
                        } else if (node.variable) {
                            value = model[i];
                        } else {
                            values_[i].push_back(0);
                            value = Evaluate(i, slot);
                            values_[i].back() = value;
                            continue;
                        }
                    }
                    values_[i].push_back(value);
                }
                ++counterexamples_;
            }

            // Exact syntactic simplification & additive pair cancellation on `term`.
            // 100% sound (identity rewrites only), never called when `sweeping == false`.
            Term Canonicalize(const Term &term) {
                const auto kind = term.kind();
                const auto ch   = term.children();
                if (kind == Kind::EQUAL && ch.size() == 2) {
                    // `(= (ite c #b1 #b0) #b1) -> c`, `(= (ite c #b1 #b0) #b0) -> (not c)`.
                    for (size_t side = 0; side < 2; ++side) {
                        const Term &ite = ch[side];
                        const Term &val = ch[1 - side];
                        if (ite.kind() == Kind::ITE && val.is_value() && val.sort().is_bv()
                            && val.sort().bv_size() == 1)
                        {
                            const auto ic = ite.children();
                            if (ic.size() == 3 && ic[0].sort().is_bool() && ic[1].is_value()
                                && ic[2].is_value())
                            {
                                const uint64_t t1 = ValueOf(ic[1], 1);
                                const uint64_t t2 = ValueOf(ic[2], 1);
                                const uint64_t tv = ValueOf(val, 1);
                                if (t1 != t2) {
                                    return tv == t1 ? ic[0] : terms_.mk_term(Kind::NOT, { ic[0] });
                                }
                            }
                        }
                    }
                    return term;
                }
                if (!term.sort().is_bv() || term.sort().bv_size() > 64) {
                    return term;
                }
                const unsigned w   = static_cast< unsigned >(term.sort().bv_size());
                const uint64_t m   = Mask(w);
                if (kind == Kind::BV_NOT && ch.size() == 1 && ch[0].kind() == Kind::BV_NOT) {
                    return ch[0].children()[0];
                }
                if (kind == Kind::BV_NEG && ch.size() == 1 && ch[0].kind() == Kind::BV_NEG) {
                    return ch[0].children()[0];
                }
                if (kind == Kind::BV_XOR && ch.size() == 2) {
                    for (size_t side = 0; side < 2; ++side) {
                        if (ch[side].is_value()) {
                            const uint64_t v = ValueOf(ch[side], w);
                            if (v == 0) {
                                return ch[1 - side];
                            }
                            if (v == m) {
                                const Term &other = ch[1 - side];
                                return other.kind() == Kind::BV_NOT ? other.children()[0]
                                                                    : terms_.mk_term(Kind::BV_NOT, { other });
                            }
                        }
                    }
                    if (ch[0].id() == ch[1].id()) {
                        return terms_.mk_bv_zero(term.sort());
                    }
                    // `(x ^ y) ^ y -> x` and `(x ^ y) ^ x -> y` (exact XOR cancellation).
                    for (size_t side = 0; side < 2; ++side) {
                        const Term &nested = ch[side];
                        const Term &other  = ch[1 - side];
                        if (nested.kind() == Kind::BV_XOR && nested.children().size() == 2) {
                            const auto nc = nested.children();
                            if (nc[0].id() == other.id()) {
                                return nc[1];
                            }
                            if (nc[1].id() == other.id()) {
                                return nc[0];
                            }
                        }
                        if (nested.kind() == Kind::BV_NOT && nested.children()[0].id() == other.id()) {
                            return terms_.mk_bv_value_uint64(term.sort(), m);
                        }
                    }
                }
                if (kind == Kind::BV_OR && ch.size() == 2) {
                    for (size_t side = 0; side < 2; ++side) {
                        if (ch[side].is_value()) {
                            const uint64_t v = ValueOf(ch[side], w);
                            if (v == 0) {
                                return ch[1 - side];
                            }
                            if (v == m) {
                                return ch[side];
                            }
                        }
                    }
                    if (ch[0].id() == ch[1].id()) {
                        return ch[0];
                    }
                }
                if (kind == Kind::BV_AND && ch.size() == 2) {
                    for (size_t side = 0; side < 2; ++side) {
                        if (ch[side].is_value()) {
                            const uint64_t v = ValueOf(ch[side], w);
                            if (v == m) {
                                return ch[1 - side];
                            }
                            if (v == 0) {
                                return ch[side];
                            }
                        }
                    }
                    if (ch[0].id() == ch[1].id()) {
                        return ch[0];
                    }
                }
                if (kind == Kind::BV_SUB && ch.size() == 2) {
                    if (ch[0].id() == ch[1].id()) {
                        return terms_.mk_bv_zero(term.sort());
                    }
                    if (ch[1].is_value() && ValueOf(ch[1], w) == 0) {
                        return ch[0];
                    }
                    if (ch[0].is_value() && ValueOf(ch[0], w) == 0) {
                        return ch[1].kind() == Kind::BV_NEG ? ch[1].children()[0]
                                                            : terms_.mk_term(Kind::BV_NEG, { ch[1] });
                    }
                }
                if (kind == Kind::BV_ADD && ch.size() == 2) {
                    for (size_t side = 0; side < 2; ++side) {
                        if (ch[side].is_value() && ValueOf(ch[side], w) == 0) {
                            return ch[1 - side];
                        }
                    }
                }
                if (kind == Kind::BV_ADD || kind == Kind::BV_SUB) {
                    // Cancel identical opposite-sign top-level summands (`+X - X -> 0`) so
                    // downstream linear synthesis sees only the surviving summands.
                    std::vector< std::pair< Term, int64_t > > summands;
                    uint64_t const_sum = 0;
                    size_t raw_leaves  = 0;
                    const auto collect = [&](auto &self, const Term &t, int64_t sign, unsigned depth) -> void {
                        if (depth > 16 || raw_leaves > 32) {
                            ++raw_leaves;
                            summands.emplace_back(t, sign);
                            return;
                        }
                        if (t.is_value()) {
                            ++raw_leaves;
                            const_sum = (const_sum + static_cast< uint64_t >(sign) * ValueOf(t, w)) & m;
                            return;
                        }
                        const auto tc = t.children();
                        if (t.kind() == Kind::BV_ADD) {
                            for (const auto &c : tc) {
                                self(self, c, sign, depth + 1);
                            }
                            return;
                        }
                        if (t.kind() == Kind::BV_SUB && tc.size() == 2) {
                            self(self, tc[0], sign, depth + 1);
                            self(self, tc[1], -sign, depth + 1);
                            return;
                        }
                        if (t.kind() == Kind::BV_NEG && tc.size() == 1) {
                            self(self, tc[0], -sign, depth + 1);
                            return;
                        }
                        ++raw_leaves;
                        for (auto &[existing, coeff] : summands) {
                            if (existing.id() == t.id()) {
                                coeff += sign;
                                return;
                            }
                        }
                        summands.emplace_back(t, sign);
                    };
                    collect(collect, term, 1, 0);
                    if (raw_leaves <= 32) {
                        bool any_canceled = false;
                        for (const auto &[t, coeff] : summands) {
                            if (coeff == 0) {
                                any_canceled = true;
                                break;
                            }
                        }
                        if (any_canceled) {
                            std::optional< Term > acc;
                            for (const auto &[t, coeff] : summands) {
                                if (coeff == 0) {
                                    continue;
                                }
                                Term piece = coeff == 1    ? t
                                           : coeff == -1   ? terms_.mk_term(Kind::BV_NEG, { t })
                                                           : terms_.mk_term(
                                                                 Kind::BV_MUL,
                                                                 { terms_.mk_bv_value_uint64(
                                                                       term.sort(),
                                                                       static_cast< uint64_t >(coeff) & m
                                                                   ),
                                                                   t }
                                                             );
                                if (!acc) {
                                    acc = piece;
                                } else if (coeff == -1) {
                                    acc = terms_.mk_term(Kind::BV_SUB, { *acc, t });
                                } else {
                                    acc = terms_.mk_term(Kind::BV_ADD, { *acc, piece });
                                }
                            }
                            if (const_sum != 0) {
                                const Term c = terms_.mk_bv_value_uint64(term.sort(), const_sum);
                                acc = acc ? terms_.mk_term(Kind::BV_ADD, { *acc, c }) : c;
                            }
                            return acc ? *acc : terms_.mk_bv_zero(term.sort());
                        }
                    }
                }
                return term;
            }

            // The node with the substitutions proved so far, children first.
            Term Rebuilt(uint32_t i, bool canonicalize) {
                const Node &node = nodes_[i];
                if (node.variable || node.term.is_value() || node.children.empty()) {
                    return node.term;
                }
                std::vector< Term > children;
                children.reserve(node.children.size());
                bool changed = false;
                const auto original = node.term.children();
                for (size_t k = 0; k < node.children.size(); ++k) {
                    children.push_back(rebuilt_[node.children[k]]);
                    changed = changed || children.back().id() != original[k].id();
                }
                Term built = changed ? terms_.mk_term(node.term.kind(), children, node.term.indices()) : node.term;
                return canonicalize ? Canonicalize(built) : built;
            }

            // Match `(bvshl x k)` or `(concat ((_ extract (W-1-k) 0) x) 0_k)` as `(1 << k) * x`.
            static bool MatchConstShiftLeft(const Term &term, Term &inner, unsigned &shift) {
                if (!term.sort().is_bv() || term.sort().bv_size() > 64) {
                    return false;
                }
                const unsigned w = static_cast< unsigned >(term.sort().bv_size());
                const auto ch    = term.children();
                if (term.kind() == Kind::BV_SHL && ch.size() == 2 && ch[1].is_value()) {
                    const uint64_t k = ValueOf(ch[1], w);
                    if (k > 0 && k < w) {
                        inner = ch[0];
                        shift = static_cast< unsigned >(k);
                        return true;
                    }
                    return false;
                }
                if (term.kind() == Kind::BV_CONCAT && ch.size() == 2 && ch[1].is_value()
                    && ch[1].sort().is_bv() && ch[1].sort().bv_size() < w)
                {
                    const unsigned k = static_cast< unsigned >(ch[1].sort().bv_size());
                    if (k > 0 && ValueOf(ch[1], k) == 0 && ch[0].kind() == Kind::BV_EXTRACT) {
                        const auto idx = ch[0].indices();
                        const Term src = ch[0].children()[0];
                        if (idx.size() == 2 && idx[1] == 0 && idx[0] == w - 1 - k && src.sort().is_bv()
                            && src.sort().bv_size() == w)
                        {
                            inner = src;
                            shift = k;
                            return true;
                        }
                    }
                }
                return false;
            }

            // Exact Theorem 1 / Theorem 2 carry-shift cancellation:
            //   ((P - Q) >>u 1) == ((P ^ Q) >>u 1) - (~P & Q) + ite(P <u Q, 2^(W-1), 0)
            //   ((P + Q) >>u 1) == ((P ^ Q) >>u 1) + (P & Q)  - ite((P + Q) <u P, 2^(W-1), 0)
            // Fires only when `rebuilt_[i]` is `bvlshr(arg, 1)` over an arithmetic sum/diff
            // and a sibling `bvlshr(other_arg, 1)` in the same formula matches `P ^ Q` (or `~(P ^ Q)`).
            std::optional< Term > TryRewriteShift1(uint32_t i) {
                const Term &rebuilt = rebuilt_[i];
                const auto rch = rebuilt.children();
                if (rebuilt.kind() != Kind::BV_SHR || rch.size() != 2) {
                    return std::nullopt;
                }
                const unsigned w = nodes_[i].width;
                if (w < 2 || !rch[1].is_value() || ValueOf(rch[1], w) != 1) {
                    return std::nullopt;
                }
                const Term arg = rch[0];
                if (arg.kind() != Kind::BV_ADD && arg.kind() != Kind::BV_SUB && arg.kind() != Kind::BV_NEG) {
                    return std::nullopt;
                }
                // Flatten `arg` into signed unit summands (up to 5).
                std::vector< std::pair< Term, int > > pieces;
                const uint64_t m = Mask(w);
                uint64_t c_acc   = 0;
                bool ok          = true;
                const auto flatten = [&](auto &self, const Term &t, int sign, unsigned depth) -> void {
                    if (!ok || depth > 8 || pieces.size() > 5) {
                        ok = false;
                        return;
                    }
                    if (t.is_value()) {
                        c_acc = (c_acc + static_cast< uint64_t >(sign) * ValueOf(t, w)) & m;
                        return;
                    }
                    const auto tc = t.children();
                    if (t.kind() == Kind::BV_ADD) {
                        for (const auto &c : tc) {
                            self(self, c, sign, depth + 1);
                        }
                        return;
                    }
                    if (t.kind() == Kind::BV_SUB && tc.size() == 2) {
                        self(self, tc[0], sign, depth + 1);
                        self(self, tc[1], -sign, depth + 1);
                        return;
                    }
                    if (t.kind() == Kind::BV_NEG && tc.size() == 1) {
                        self(self, tc[0], -sign, depth + 1);
                        return;
                    }
                    pieces.emplace_back(t, sign);
                };
                flatten(flatten, arg, 1, 0);
                if (!ok) {
                    return std::nullopt;
                }
                if (c_acc != 0) {
                    pieces.emplace_back(terms_.mk_bv_value_uint64(arg.sort(), c_acc), 1);
                }
                const size_t n = pieces.size();
                if (n < 2 || n > 5) {
                    return std::nullopt;
                }
                // Evaluate each summand on all sample slots once.
                const size_t nslots = values_[i].size();
                std::vector< std::vector< uint64_t > > pvals(n, std::vector< uint64_t >(nslots, 0));
                std::unordered_map< uint64_t, uint64_t > memo;
                try {
                    for (unsigned slot = 0; slot < nslots; ++slot) {
                        if (slot == kScratch) {
                            continue;
                        }
                        memo.clear();
                        for (size_t k = 0; k < n; ++k) {
                            pvals[k][slot] = EvaluateTerm(pieces[k].first, slot, memo);
                        }
                    }
                } catch (const std::invalid_argument &) {
                    return std::nullopt;
                }

                const auto build_sum = [&](uint32_t mask_bits, int flip) -> Term {
                    std::optional< Term > acc;
                    for (size_t k = 0; k < n; ++k) {
                        if (((mask_bits >> k) & 1u) == 0u) {
                            continue;
                        }
                        const int s = pieces[k].second * flip;
                        const Term &t = pieces[k].first;
                        if (!acc) {
                            acc = s > 0 ? t : terms_.mk_term(Kind::BV_NEG, { t });
                        } else if (s > 0) {
                            acc = terms_.mk_term(Kind::BV_ADD, { *acc, t });
                        } else {
                            acc = terms_.mk_term(Kind::BV_SUB, { *acc, t });
                        }
                    }
                    return Canonicalize(*acc);
                };

                const uint32_t full = (uint32_t{ 1 } << n) - 1u;
                std::vector< uint64_t > xvals(nslots, 0);
                std::vector< uint64_t > nxvals(nslots, 0);
                for (const bool is_sub : { true, false }) {
                    for (uint32_t pmask = 1; pmask < full; ++pmask) {
                        const uint32_t qmask = full ^ pmask;
                        if (!is_sub && pmask > qmask) {
                            continue;
                        }
                        for (unsigned slot = 0; slot < nslots; ++slot) {
                            if (slot == kScratch) {
                                continue;
                            }
                            uint64_t pv = 0;
                            uint64_t qv = 0;
                            for (size_t k = 0; k < n; ++k) {
                                const uint64_t s = static_cast< uint64_t >(pieces[k].second);
                                if ((pmask >> k) & 1u) {
                                    pv += s * pvals[k][slot];
                                } else {
                                    qv += (is_sub ? (0 - s) : s) * pvals[k][slot];
                                }
                            }
                            const uint64_t xv = (pv ^ qv) & m;
                            xvals[slot]       = xv;
                            nxvals[slot]      = (~xv) & m;
                        }
                        for (const bool inverted : { false, true }) {
                            const auto &target_vals = inverted ? nxvals : xvals;
                            const auto it = shift1_by_arg_.find(HashValues(target_vals, w));
                            if (it == shift1_by_arg_.end()) {
                                continue;
                            }
                            for (const uint32_t j : it->second) {
                                if (j == i || nodes_[j].width != w) {
                                    continue;
                                }
                                const uint32_t other_arg_idx = nodes_[j].children[0];
                                bool all_match               = true;
                                for (unsigned slot = 0; slot < nslots; ++slot) {
                                    if (slot != kScratch && values_[other_arg_idx][slot] != target_vals[slot]) {
                                        all_match = false;
                                        break;
                                    }
                                }
                                if (!all_match) {
                                    continue;
                                }
                                const Term P = build_sum(pmask, 1);
                                const Term Q = build_sum(qmask, is_sub ? -1 : 1);
                                const Term other_shift = j < i ? rebuilt_[j] : Canonicalize(nodes_[j].term);
                                const Term other_arg =
                                    j < i ? rebuilt_[other_arg_idx] : Canonicalize(nodes_[other_arg_idx].term);
                                const Term target_xor =
                                    inverted ? Canonicalize(terms_.mk_term(Kind::BV_NOT, { other_arg })) : other_arg;
                                const Term pxq = Canonicalize(terms_.mk_term(Kind::BV_XOR, { P, Q }));
                                if (pxq.id() != target_xor.id()
                                    && Prove(pxq, target_xor, false) != bitwuzla::Result::UNSAT)
                                {
                                    continue;
                                }
                                const Term combined = Canonicalize(
                                    terms_.mk_term(is_sub ? Kind::BV_SUB : Kind::BV_ADD, { P, Q })
                                );
                                if (combined.id() != arg.id()
                                    && Prove(combined, arg, false) != bitwuzla::Result::UNSAT)
                                {
                                    continue;
                                }
                                const auto sort   = arg.sort();
                                const Term top    = terms_.mk_bv_value_uint64(sort, uint64_t{ 1 } << (w - 1));
                                const Term zero   = terms_.mk_bv_zero(sort);
                                const Term shiftx = inverted
                                    ? terms_.mk_term(
                                          Kind::BV_XOR, { terms_.mk_term(Kind::BV_NOT, { other_shift }), top }
                                      )
                                    : other_shift;
                                if (is_sub) {
                                    const Term borrow = terms_.mk_term(
                                        Kind::ITE, { terms_.mk_term(Kind::BV_ULT, { P, Q }), top, zero }
                                    );
                                    const Term and_not = terms_.mk_term(
                                        Kind::BV_AND, { Canonicalize(terms_.mk_term(Kind::BV_NOT, { P })), Q }
                                    );
                                    return Canonicalize(terms_.mk_term(
                                        Kind::BV_ADD, { terms_.mk_term(Kind::BV_SUB, { shiftx, and_not }), borrow }
                                    ));
                                }
                                const Term carry = terms_.mk_term(
                                    Kind::ITE, { terms_.mk_term(Kind::BV_ULT, { arg, P }), top, zero }
                                );
                                const Term pq_and = terms_.mk_term(Kind::BV_AND, { P, Q });
                                return Canonicalize(terms_.mk_term(
                                    Kind::BV_SUB, { terms_.mk_term(Kind::BV_ADD, { shiftx, pq_and }), carry }
                                ));
                            }
                        }
                    }
                }
                return std::nullopt;
            }

            // The free constants `term` depends on, as nodes, or nothing when
            // there are more than kMaxSupport.
            const std::vector< uint32_t > *Support(const Term &term) {
                if (auto found = support_.find(term.id()); found != support_.end()) {
                    return found->second ? &*found->second : nullptr;
                }
                std::optional< std::vector< uint32_t > > result;
                if (term.is_const()) {
                    if (auto found = index_.find(term.id()); found != index_.end()) {
                        result = std::vector< uint32_t >{ found->second };
                    }
                } else {
                    std::vector< uint32_t > all;
                    bool fits = true;
                    for (const auto &child : term.children()) {
                        const auto *inner = Support(child);
                        if (inner == nullptr) {
                            fits = false;
                            break;
                        }
                        for (uint32_t variable : *inner) {
                            if (std::find(all.begin(), all.end(), variable) == all.end()) {
                                all.push_back(variable);
                            }
                        }
                        if (all.size() > kMaxSupport) {
                            fits = false;
                            break;
                        }
                    }
                    if (fits) {
                        std::sort(all.begin(), all.end());
                        result = std::move(all);
                    }
                }
                auto &slot = support_[term.id()];
                slot       = std::move(result);
                return slot ? &*slot : nullptr;
            }

            // Whether `term` computes anything but bitwise logic.
            bool Arithmetic(const Term &term) {
                if (auto found = arithmetic_.find(term.id()); found != arithmetic_.end()) {
                    return found->second;
                }
                bool result = false;
                if (!term.is_const() && !term.is_value()) {
                    switch (term.kind()) {
                        case Kind::BV_AND:
                        case Kind::BV_OR:
                        case Kind::BV_XOR:
                        case Kind::BV_NOT:
                        case Kind::BV_XNOR:
                        case Kind::BV_NAND:
                        case Kind::BV_NOR:
                            break;
                        default:
                            result = true;
                    }
                    for (const auto &child : term.children()) {
                        result = result || Arithmetic(child);
                    }
                }
                arithmetic_[term.id()] = result;
                return result;
            }

            // ---- linear MBA over atoms ------------------------------------

            // The subterms a linear MBA reading of a term treats as opaque: what
            // is below `+`, `-`, negation and multiplication by a constant, and
            // below `&`, `|`, `^` and `~` with no constant but 0 and -1 in them.
            struct AffineSubst
            {
                size_t atom_index = 0;
                int sign          = 1;
                uint64_t offset   = 0; // `orig = sign * atoms[atom_index] + offset`
            };

            struct LinearShape
            {
                std::vector< Term > atoms;
                std::unordered_set< uint64_t > bitwise_atoms;
                std::unordered_map< uint64_t, AffineSubst > affine_subst;
                std::vector< Term > prove_atoms; // free atoms for `Prove` when `affine_subst` aligns bases
                bool fits = true;
                // The terms already walked, as read under a bitwise operator
                // and as read under an arithmetic one. Terms are shared, so a
                // walk that does not remember them is exponential in the depth
                // of a chain such as `t + t`.
                std::unordered_set< uint64_t > walked_bitwise;
                std::unordered_set< uint64_t > walked_arithmetic;
            };

            // A term's value at one assignment of the atoms, per term, for the
            // same reason; one per way of reading a term.
            using TermValues = std::unordered_map< uint64_t, uint64_t >;

            static int AtomIndex(const LinearShape &shape, const Term &term) {
                for (size_t index = 0; index < shape.atoms.size(); ++index) {
                    if (shape.atoms[index].id() == term.id()) {
                        return static_cast< int >(index);
                    }
                }
                return -1;
            }

            static void AtomsOf(const Term &term, bool bitwise, LinearShape &shape) {
                if (!shape.fits
                    || !(bitwise ? shape.walked_bitwise : shape.walked_arithmetic).insert(term.id()).second)
                {
                    return;
                }
                if (term.is_value()) {
                    if (bitwise) {
                        const auto width = static_cast< unsigned >(term.sort().bv_size());
                        const uint64_t value = ValueOf(term, width);
                        shape.fits = value == 0 || value == Mask(width);
                    }
                    return;
                }
                if (!term.is_const()) {
                    const auto children = term.children();
                    if (!bitwise) {
                        Term shifted_inner;
                        unsigned shift_amt = 0;
                        if (MatchConstShiftLeft(term, shifted_inner, shift_amt)) {
                            AtomsOf(shifted_inner, false, shape);
                            return;
                        }
                    }
                    switch (term.kind()) {
                        case Kind::BV_ADD:
                        case Kind::BV_SUB:
                        case Kind::BV_NEG:
                            if (bitwise) {
                                break;
                            }
                            for (const auto &child : children) {
                                AtomsOf(child, false, shape);
                            }
                            return;
                        case Kind::BV_MUL:
                            if (bitwise || children.size() != 2
                                || !(children[0].is_value() || children[1].is_value()))
                            {
                                break;
                            }
                            AtomsOf(children[0].is_value() ? children[1] : children[0], false, shape);
                            return;
                        case Kind::BV_AND:
                        case Kind::BV_OR:
                        case Kind::BV_XOR:
                        case Kind::BV_NOT:
                            for (const auto &child : children) {
                                AtomsOf(child, true, shape);
                            }
                            return;
                        default:
                            break;
                    }
                }
                if (bitwise) {
                    shape.bitwise_atoms.insert(term.id());
                }
                if (AtomIndex(shape, term) < 0) {
                    shape.atoms.push_back(term);
                    // Allow up to `kMaxSupport + 1` before affine-basis alignment merges `x` into `x + c`.
                    shape.fits = shape.atoms.size() <= kMaxSupport + 1;
                }
            }

            // If an arithmetic-only atom `x` is a constant shift of a bitwise atom `A = x + c`
            // (e.g., `((v2 + x) - 2*(v2 & (x + c))) + c`), substitute `x = A - c` so `x` and `A`
            // collapse into one atom and cancel `c`.
            static void AlignAffineAtoms(LinearShape &shape, uint64_t mask) {
                if (!shape.fits || shape.atoms.size() < 2) {
                    shape.fits = shape.fits && shape.atoms.size() <= kMaxSupport;
                    return;
                }
                std::unordered_map< uint64_t, Term > base_of_aligned;
                std::vector< Term > kept;
                kept.reserve(shape.atoms.size());
                // Keep all bitwise atoms first; check arithmetic-only atoms against them.
                for (const auto &atom : shape.atoms) {
                    if (shape.bitwise_atoms.contains(atom.id())) {
                        kept.push_back(atom);
                    }
                }
                for (const auto &atom : shape.atoms) {
                    if (shape.bitwise_atoms.contains(atom.id())) {
                        continue;
                    }
                    bool merged = false;
                    for (size_t idx = 0; idx < kept.size(); ++idx) {
                        const Term &A = kept[idx];
                        const auto ch = A.children();
                        if (A.kind() == Kind::BV_ADD && ch.size() == 2) {
                            for (size_t side = 0; side < 2; ++side) {
                                if (ch[side].id() == atom.id() && ch[1 - side].is_value()) {
                                    const uint64_t c = ValueOf(ch[1 - side], static_cast< unsigned >(A.sort().bv_size()));
                                    shape.affine_subst[atom.id()] = AffineSubst{ idx, 1, (0 - c) & mask };
                                    base_of_aligned[A.id()]       = atom;
                                    merged                        = true;
                                    break;
                                }
                            }
                        } else if (A.kind() == Kind::BV_SUB && ch.size() == 2) {
                            if (ch[0].id() == atom.id() && ch[1].is_value()) {
                                const uint64_t c = ValueOf(ch[1], static_cast< unsigned >(A.sort().bv_size()));
                                shape.affine_subst[atom.id()] = AffineSubst{ idx, 1, c & mask };
                                base_of_aligned[A.id()]       = atom;
                                merged                        = true;
                            } else if (ch[1].id() == atom.id() && ch[0].is_value()) {
                                const uint64_t c = ValueOf(ch[0], static_cast< unsigned >(A.sort().bv_size()));
                                shape.affine_subst[atom.id()] = AffineSubst{ idx, -1, c & mask };
                                base_of_aligned[A.id()]       = atom;
                                merged                        = true;
                            }
                        } else if (A.kind() == Kind::BV_NEG && ch.size() == 1 && ch[0].id() == atom.id()) {
                            shape.affine_subst[atom.id()] = AffineSubst{ idx, -1, 0 };
                            base_of_aligned[A.id()]       = atom;
                            merged                        = true;
                        }
                        if (merged) {
                            break;
                        }
                    }
                    if (!merged) {
                        kept.push_back(atom);
                    }
                }
                shape.atoms = std::move(kept);
                shape.fits  = shape.atoms.size() <= kMaxSupport;
                if (!shape.affine_subst.empty()) {
                    shape.prove_atoms.reserve(shape.atoms.size());
                    for (const auto &atom : shape.atoms) {
                        if (const auto it = base_of_aligned.find(atom.id()); it != base_of_aligned.end()) {
                            shape.prove_atoms.push_back(it->second);
                        } else {
                            shape.prove_atoms.push_back(atom);
                        }
                    }
                }
            }

            // The bitwise part at one-bit inputs: 0 or 1.
            static uint64_t
            EvaluateBit(const Term &term, const LinearShape &shape, size_t bits, TermValues &memo) {
                if (const auto found = memo.find(term.id()); found != memo.end()) {
                    return found->second;
                }
                const uint64_t value = EvaluateBitUncached(term, shape, bits, memo);
                memo.emplace(term.id(), value);
                return value;
            }

            static uint64_t
            EvaluateBitUncached(const Term &term, const LinearShape &shape, size_t bits, TermValues &memo) {
                if (term.is_value()) {
                    return ValueOf(term, static_cast< unsigned >(term.sort().bv_size())) != 0 ? 1 : 0;
                }
                if (const int atom = AtomIndex(shape, term); atom >= 0) {
                    return (bits >> atom) & 1;
                }
                const auto children = term.children();
                uint64_t result     = term.kind() == Kind::BV_AND ? 1 : 0;
                for (const auto &child : children) {
                    const uint64_t value = EvaluateBit(child, shape, bits, memo);
                    switch (term.kind()) {
                        case Kind::BV_NOT:
                            return value ^ 1;
                        case Kind::BV_AND:
                            result &= value;
                            break;
                        case Kind::BV_OR:
                            result |= value;
                            break;
                        default:
                            result ^= value;
                            break;
                    }
                }
                return result;
            }

            struct LinearValues
            {
                TermValues linear;
                TermValues bit;
            };

            // The linear MBA signature: integers modulo the width, the bitwise
            // parts at one-bit inputs, and a constant c as -c times the
            // all-ones function.
            static uint64_t EvaluateLinear(
                const Term &term, const LinearShape &shape, size_t bits, uint64_t mask, LinearValues &memo
            ) {
                if (const auto found = memo.linear.find(term.id()); found != memo.linear.end()) {
                    return found->second;
                }
                const uint64_t value = EvaluateLinearUncached(term, shape, bits, mask, memo);
                memo.linear.emplace(term.id(), value);
                return value;
            }

            static uint64_t EvaluateLinearUncached(
                const Term &term, const LinearShape &shape, size_t bits, uint64_t mask, LinearValues &memo
            ) {
                if (term.is_value()) {
                    return (0 - ValueOf(term, static_cast< unsigned >(term.sort().bv_size()))) & mask;
                }
                if (const int atom = AtomIndex(shape, term); atom >= 0) {
                    return (bits >> atom) & 1;
                }
                if (const auto sub = shape.affine_subst.find(term.id()); sub != shape.affine_subst.end()) {
                    const uint64_t av = (bits >> sub->second.atom_index) & 1;
                    const uint64_t signed_av = sub->second.sign >= 0 ? av : (0 - av);
                    // Constant `offset` in linear signature is `-offset` (since constant `1 = -all_ones`).
                    return (signed_av - sub->second.offset) & mask;
                }
                Term shifted_inner;
                unsigned shift_amt = 0;
                if (MatchConstShiftLeft(term, shifted_inner, shift_amt)) {
                    return ((uint64_t{ 1 } << shift_amt) * EvaluateLinear(shifted_inner, shape, bits, mask, memo))
                        & mask;
                }
                const auto children = term.children();
                switch (term.kind()) {
                    case Kind::BV_ADD: {
                        uint64_t sum = 0;
                        for (const auto &child : children) {
                            sum += EvaluateLinear(child, shape, bits, mask, memo);
                        }
                        return sum & mask;
                    }
                    case Kind::BV_SUB:
                        return (EvaluateLinear(children[0], shape, bits, mask, memo)
                                - EvaluateLinear(children[1], shape, bits, mask, memo))
                            & mask;
                    case Kind::BV_NEG:
                        return (0 - EvaluateLinear(children[0], shape, bits, mask, memo)) & mask;
                    case Kind::BV_MUL: {
                        const Term &factor = children[0].is_value() ? children[0] : children[1];
                        const Term &other  = children[0].is_value() ? children[1] : children[0];
                        return (ValueOf(factor, static_cast< unsigned >(factor.sort().bv_size()))
                                * EvaluateLinear(other, shape, bits, mask, memo))
                            & mask;
                    }
                    default:
                        return EvaluateBit(term, shape, bits, memo.bit);
                }
            }

            // The value of a term built from nodes, at one input slot.
            uint64_t EvaluateTerm(
                const Term &term, unsigned slot, std::unordered_map< uint64_t, uint64_t > &memo
            ) const {
                if (const auto found = index_.find(term.id()); found != index_.end()) {
                    if (!nodes_[found->second].simulated) {
                        throw std::invalid_argument("not simulated");
                    }
                    return values_[found->second][slot];
                }
                if (const auto found = memo.find(term.id()); found != memo.end()) {
                    return found->second;
                }
                const unsigned width = WidthOf(term);
                uint64_t result      = 0;
                if (term.is_value()) {
                    result = ValueOf(term, width);
                } else if (term.is_const()) {
                    throw std::invalid_argument("a constant the formula does not hold");
                } else {
                    Node shape;
                    shape.term  = term;
                    shape.width = width;
                    if (!Simulable(shape)) {
                        throw std::invalid_argument("an operator the sweep does not evaluate");
                    }
                    std::vector< uint64_t > operands;
                    std::vector< unsigned > widths;
                    for (const auto &child : term.children()) {
                        operands.push_back(EvaluateTerm(child, slot, memo));
                        widths.push_back(WidthOf(child));
                    }
                    result = Apply(term, width, operands, widths);
                }
                memo.emplace(term.id(), result);
                return result;
            }

            static unsigned WidthOf(const Term &term) {
                const auto sort = term.sort();
                if (sort.is_bool()) {
                    return 0;
                }
                if (!sort.is_bv() || sort.bv_size() > 64) {
                    throw std::invalid_argument("wider than the sweep evaluates");
                }
                return static_cast< unsigned >(sort.bv_size());
            }

            static size_t OperationsAbove(
                const Term &term, const LinearShape &shape, std::unordered_set< uint64_t > &seen
            ) {
                if (term.is_value() || term.is_const() || AtomIndex(shape, term) >= 0
                    || !seen.insert(term.id()).second)
                {
                    return 0;
                }
                size_t count = 1;
                for (const auto &child : term.children()) {
                    count += OperationsAbove(child, shape, seen);
                }
                return count;
            }

            // Build a minimal pure bitwise term for a 0/1 truth table over `atoms` (size 1..3).
            Term BuildBitwiseFromTable(
                const std::vector< Term > &atoms, const std::vector< uint64_t > &table, const bitwuzla::Sort &sort
            ) {
                const size_t k = atoms.size();
                if (k == 1) {
                    const unsigned bits = static_cast< unsigned >((table[0] & 1) | ((table[1] & 1) << 1));
                    switch (bits) {
                        case 0: return terms_.mk_bv_zero(sort);
                        case 1: return terms_.mk_term(Kind::BV_NOT, { atoms[0] });
                        case 2: return atoms[0];
                        default: return terms_.mk_bv_value_uint64(sort, Mask(static_cast< unsigned >(sort.bv_size())));
                    }
                }
                if (k == 2) {
                    const unsigned bits = static_cast< unsigned >(
                        (table[0] & 1) | ((table[1] & 1) << 1) | ((table[2] & 1) << 2) | ((table[3] & 1) << 3)
                    );
                    const Term &a = atoms[0];
                    const Term &b = atoms[1];
                    const auto neg = [&](const Term &x) { return terms_.mk_term(Kind::BV_NOT, { x }); };
                    switch (bits) {
                        case 0x0: return terms_.mk_bv_zero(sort);
                        case 0x1: return neg(terms_.mk_term(Kind::BV_OR, { a, b }));
                        case 0x2: return terms_.mk_term(Kind::BV_AND, { a, neg(b) });
                        case 0x3: return neg(b);
                        case 0x4: return terms_.mk_term(Kind::BV_AND, { neg(a), b });
                        case 0x5: return neg(a);
                        case 0x6: return terms_.mk_term(Kind::BV_XOR, { a, b });
                        case 0x7: return neg(terms_.mk_term(Kind::BV_AND, { a, b }));
                        case 0x8: return terms_.mk_term(Kind::BV_AND, { a, b });
                        case 0x9: return neg(terms_.mk_term(Kind::BV_XOR, { a, b }));
                        case 0xA: return a;
                        case 0xB: return terms_.mk_term(Kind::BV_OR, { a, neg(b) });
                        case 0xC: return b;
                        case 0xD: return terms_.mk_term(Kind::BV_OR, { neg(a), b });
                        case 0xE: return terms_.mk_term(Kind::BV_OR, { a, b });
                        default:  return terms_.mk_bv_value_uint64(sort, Mask(static_cast< unsigned >(sort.bv_size())));
                    }
                }
                // k == 3: algebraic normal form (XOR of ANDs), folding constant 1 into BV_NOT.
                std::vector< uint64_t > anf = table;
                for (size_t bit = 0; bit < k; ++bit) {
                    for (size_t subset = 0; subset < anf.size(); ++subset) {
                        if ((subset >> bit) & 1) {
                            anf[subset] ^= anf[subset ^ (size_t{ 1 } << bit)];
                        }
                    }
                }
                std::optional< Term > result;
                for (size_t subset = 1; subset < anf.size(); ++subset) {
                    if ((anf[subset] & 1) == 0) {
                        continue;
                    }
                    std::optional< Term > prod;
                    for (size_t pos = 0; pos < k; ++pos) {
                        if ((subset >> pos) & 1) {
                            prod = prod ? terms_.mk_term(Kind::BV_AND, { *prod, atoms[pos] }) : atoms[pos];
                        }
                    }
                    result = result ? terms_.mk_term(Kind::BV_XOR, { *result, *prod }) : *prod;
                }
                if ((anf[0] & 1) != 0) {
                    return result ? terms_.mk_term(Kind::BV_NOT, { *result })
                                  : terms_.mk_bv_value_uint64(sort, Mask(static_cast< unsigned >(sort.bv_size())));
                }
                return result ? *result : terms_.mk_bv_zero(sort);
            }

            Term BuildConjunctionSum(
                const std::vector< Term > &atoms, const std::vector< uint64_t > &coefficients,
                const bitwuzla::Sort &sort, uint64_t mask
            ) {
                const size_t count = atoms.size();
                std::optional< Term > pos;
                std::optional< Term > neg;
                const auto add_to = [&](std::optional< Term > &acc, const Term &t) {
                    acc = acc ? terms_.mk_term(Kind::BV_ADD, { *acc, t }) : t;
                };
                for (size_t subset = 0; subset < coefficients.size(); ++subset) {
                    const uint64_t coefficient = coefficients[subset];
                    if (coefficient == 0) {
                        continue;
                    }
                    std::optional< Term > product;
                    for (size_t position = 0; position < count; ++position) {
                        if ((subset >> position) & 1) {
                            const Term &atom = atoms[position];
                            product = product ? terms_.mk_term(Kind::BV_AND, { *product, atom }) : atom;
                        }
                    }
                    if (!product) {
                        add_to(pos, terms_.mk_bv_value_uint64(sort, (0 - coefficient) & mask));
                    } else if (coefficient == 1) {
                        add_to(pos, *product);
                    } else if (coefficient == mask) {
                        add_to(neg, *product);
                    } else {
                        add_to(
                            pos,
                            terms_.mk_term(
                                Kind::BV_MUL, { terms_.mk_bv_value_uint64(sort, coefficient), *product }
                            )
                        );
                    }
                }
                if (pos && neg) {
                    return terms_.mk_term(Kind::BV_SUB, { *pos, *neg });
                }
                if (pos) {
                    return *pos;
                }
                if (neg) {
                    return terms_.mk_term(Kind::BV_NEG, { *neg });
                }
                return terms_.mk_bv_zero(sort);
            }

            // Node `i` read as a linear MBA over at most three atoms - arithmetic
            // subterms the bitwise operators apply to, as `t` in
            // `2 * (t & x) + (t ^ x)` - and rewritten from its signature into a
            // pure bitwise form when its signature is {0,1}-valued, or into the
            // smaller of conjunction-sum vs complemented conjunction-sum `~g`.
            std::optional< Term > SynthesizeLinear(uint32_t i) {
                const Node &node = nodes_[i];
                if (node.width == 0) {
                    return std::nullopt;
                }
                const Term &rebuilt = rebuilt_[i];
                if (rebuilt.is_const() || rebuilt.is_value()) {
                    return std::nullopt;
                }
                const uint64_t mask = Mask(node.width);
                LinearShape shape;
                AtomsOf(rebuilt, false, shape);
                AlignAffineAtoms(shape, mask);
                if (!shape.fits || shape.atoms.empty()
                    || (shape.atoms.size() == 1 && shape.atoms[0].id() == rebuilt.id()))
                {
                    return std::nullopt;
                }
                for (const auto &atom : shape.atoms) {
                    if (!atom.sort().is_bv() || atom.sort().bv_size() != node.width) {
                        return std::nullopt;
                    }
                }
                std::unordered_set< uint64_t > seen;
                const size_t before = OperationsAbove(rebuilt, shape, seen);

                const size_t count = shape.atoms.size();
                std::vector< uint64_t > raw_eval(size_t{ 1 } << count);
                bool pure_bitwise = true;
                for (size_t bits = 0; bits < raw_eval.size(); ++bits) {
                    LinearValues values;
                    raw_eval[bits] = EvaluateLinear(rebuilt, shape, bits, mask, values);
                    if (raw_eval[bits] > 1) {
                        pure_bitwise = false;
                    }
                }
                std::vector< uint64_t > coefficients = raw_eval;
                for (size_t bit = 0; bit < count; ++bit) {
                    for (size_t bits = 0; bits < coefficients.size(); ++bits) {
                        if ((bits >> bit) & 1) {
                            coefficients[bits] =
                                (coefficients[bits] - coefficients[bits ^ (size_t{ 1 } << bit)]) & mask;
                        }
                    }
                }

                std::unordered_map< uint64_t, uint64_t > memo;
                try {
                    for (unsigned slot = 0; slot < values_[i].size(); ++slot) {
                        if (slot == kScratch) {
                            continue;
                        }
                        memo.clear();
                        std::vector< uint64_t > atoms;
                        for (const auto &atom : shape.atoms) {
                            atoms.push_back(EvaluateTerm(atom, slot, memo));
                        }
                        uint64_t value = 0;
                        for (size_t subset = 0; subset < coefficients.size(); ++subset) {
                            uint64_t product = mask;
                            for (size_t position = 0; position < count; ++position) {
                                if ((subset >> position) & 1) {
                                    product &= atoms[position];
                                }
                            }
                            value += coefficients[subset] * product;
                        }
                        if ((value & mask) != values_[i][slot]) {
                            return std::nullopt;
                        }
                    }
                } catch (const std::invalid_argument &) {
                    return std::nullopt;
                }

                const auto sort = terms_.mk_bv_sort(node.width);
                Term candidate  = pure_bitwise
                    ? BuildBitwiseFromTable(shape.atoms, raw_eval, sort)
                    : BuildConjunctionSum(shape.atoms, coefficients, sort, mask);
                if (!pure_bitwise && coefficients[0] == 1) {
                    // Check `~g` where `g = -1 - f` (e.g., `(~v2 & v1) - (v2 & ~v1) - 1 == ~(v2 - v1)`).
                    std::vector< uint64_t > neg_coeffs(coefficients.size(), 0);
                    for (size_t subset = 0; subset < coefficients.size(); ++subset) {
                        neg_coeffs[subset] = (0 - coefficients[subset]) & mask;
                    }
                    neg_coeffs[0] = (neg_coeffs[0] + 1) & mask;
                    const Term comp =
                        terms_.mk_term(Kind::BV_NOT, { BuildConjunctionSum(shape.atoms, neg_coeffs, sort, mask) });
                    std::unordered_set< uint64_t > s1;
                    std::unordered_set< uint64_t > s2;
                    if (OperationsAbove(comp, shape, s2) <= OperationsAbove(candidate, shape, s1)) {
                        candidate = comp;
                    }
                }
                candidate = Canonicalize(candidate);
                std::unordered_set< uint64_t > seen_after;
                const size_t after = OperationsAbove(candidate, shape, seen_after);
                const bool drops_arith = pure_bitwise && Arithmetic(rebuilt);
                if (after > before || (after == before && !drops_arith)) {
                    return std::nullopt;
                }
                linear_atoms_ = shape.prove_atoms.empty() ? shape.atoms : shape.prove_atoms;
                return candidate;
            }

            // The bitwise function of its variables node `i` computes, when its
            // values say it computes one: evaluated with each variable all ones
            // or all zeros, turned into algebraic normal form (an XOR of ANDs of
            // variables, each under a constant mask), and checked against every
            // input there is.
            std::optional< Term > Synthesize(uint32_t i) {
                const Node &node = nodes_[i];
                if (node.width == 0) {
                    return std::nullopt;
                }
                const auto *variables = Support(rebuilt_[i]);
                if (variables == nullptr || variables->empty() || !Arithmetic(rebuilt_[i])) {
                    return std::nullopt;
                }
                for (uint32_t variable : *variables) {
                    if (nodes_[variable].width != node.width) {
                        return std::nullopt;
                    }
                }

                std::vector< uint32_t > cone;
                {
                    std::unordered_set< uint32_t > seen{ i };
                    std::vector< uint32_t > stack{ i };
                    while (!stack.empty()) {
                        const uint32_t at = stack.back();
                        stack.pop_back();
                        cone.push_back(at);
                        for (uint32_t child : nodes_[at].children) {
                            if (seen.insert(child).second) {
                                stack.push_back(child);
                            }
                        }
                        if (cone.size() > kMaxSynthesisCone) {
                            return std::nullopt;
                        }
                    }
                    std::sort(cone.begin(), cone.end()); // children first
                }

                const size_t count = variables->size();
                const uint64_t mask = Mask(node.width);
                std::vector< uint64_t > anf(size_t{ 1 } << count);
                for (size_t minterm = 0; minterm < anf.size(); ++minterm) {
                    for (uint32_t at : cone) {
                        const Node &inner = nodes_[at];
                        if (inner.term.is_value()) {
                            continue; // the same in every slot
                        }
                        if (inner.variable) {
                            const auto position =
                                std::find(variables->begin(), variables->end(), at) - variables->begin();
                            const bool set = static_cast< size_t >(position) < count && ((minterm >> position) & 1);
                            values_[at][kScratch] = set ? Mask(inner.width) : 0;
                        } else {
                            values_[at][kScratch] = Evaluate(at, kScratch);
                        }
                    }
                    anf[minterm] = values_[i][kScratch];
                }
                for (size_t bit = 0; bit < count; ++bit) {
                    for (size_t minterm = 0; minterm < anf.size(); ++minterm) {
                        if ((minterm >> bit) & 1) {
                            anf[minterm] ^= anf[minterm ^ (size_t{ 1 } << bit)];
                        }
                    }
                }
                for (size_t slot = 0; slot < values_[i].size(); ++slot) {
                    if (slot == kScratch) {
                        continue;
                    }
                    uint64_t value = 0;
                    for (size_t minterm = 0; minterm < anf.size(); ++minterm) {
                        if (anf[minterm] == 0) {
                            continue;
                        }
                        uint64_t product = mask;
                        for (size_t position = 0; position < count; ++position) {
                            if ((minterm >> position) & 1) {
                                product &= values_[(*variables)[position]][slot];
                            }
                        }
                        value ^= product & anf[minterm];
                    }
                    if ((value & mask) != values_[i][slot]) {
                        return std::nullopt;
                    }
                }

                const auto sort = terms_.mk_bv_sort(node.width);
                std::optional< Term > result;
                for (size_t minterm = 0; minterm < anf.size(); ++minterm) {
                    if (anf[minterm] == 0) {
                        continue;
                    }
                    std::optional< Term > product;
                    for (size_t position = 0; position < count; ++position) {
                        if ((minterm >> position) & 1) {
                            const Term &variable = nodes_[(*variables)[position]].term;
                            product = product ? terms_.mk_term(Kind::BV_AND, { *product, variable }) : variable;
                        }
                    }
                    const Term coefficient = terms_.mk_bv_value_uint64(sort, anf[minterm]);
                    const Term monomial    = !product ? coefficient
                           : anf[minterm] == mask   ? *product
                                                    : terms_.mk_term(Kind::BV_AND, { *product, coefficient });
                    result = result ? terms_.mk_term(Kind::BV_XOR, { *result, monomial }) : monomial;
                }
                return result ? *result : terms_.mk_bv_zero(sort);
            }

            // `lhs != rhs` with every subterm the two sides share replaced by a
            // fresh constant: if that is unsatisfiable, so is the lemma.
            // `lhs != rhs` with the terms both sides share cut free - or, given
            // `atoms`, with exactly those cut free.
            Term Generalized(const Term &lhs, const Term &rhs, const std::vector< Term > *atoms = nullptr) {
                const auto gather = [](const Term &root) {
                    std::unordered_set< uint64_t > seen;
                    std::vector< Term > stack{ root };
                    while (!stack.empty()) {
                        Term term = stack.back();
                        stack.pop_back();
                        if (!seen.insert(term.id()).second) {
                            continue;
                        }
                        for (const auto &child : term.children()) {
                            stack.push_back(child);
                        }
                    }
                    return seen;
                };
                const auto left  = atoms == nullptr ? gather(lhs) : std::unordered_set< uint64_t >{};
                const auto right = atoms == nullptr ? gather(rhs) : std::unordered_set< uint64_t >{};
                // When `rhs` is a constant (or shares no non-trivial subterms with `lhs`),
                // also allow cutting maximal repeated non-leaf subterms inside `lhs`
                // (e.g., `(~@def3 + v3) & (@def3 - v3) == 0` -> `(~t + v3) & (t - v3) == 0`).
                std::unordered_set< uint64_t > repeated_in_lhs;
                if (atoms == nullptr && rhs.is_value()) {
                    std::unordered_map< uint64_t, unsigned > refs;
                    std::unordered_set< uint64_t > visited;
                    std::vector< Term > stack{ lhs };
                    while (!stack.empty()) {
                        Term term = stack.back();
                        stack.pop_back();
                        if (term.is_value() || term.is_const()) {
                            continue;
                        }
                        if (!visited.insert(term.id()).second) {
                            continue;
                        }
                        for (const auto &child : term.children()) {
                            if (!child.is_value() && !child.is_const()) {
                                ++refs[child.id()];
                                stack.push_back(child);
                            }
                        }
                    }
                    for (const auto &[id, cnt] : refs) {
                        if (cnt >= 2) {
                            repeated_in_lhs.insert(id);
                        }
                    }
                }
                std::unordered_map< uint64_t, Term > cut;
                const auto rebuild = [&](const Term &root) {
                    std::vector< std::pair< Term, bool > > stack{ { root, false } };
                    while (!stack.empty()) {
                        auto [term, expanded] = stack.back();
                        stack.pop_back();
                        if (cut.count(term.id()) != 0) {
                            continue;
                        }
                        if (term.is_value() || term.is_const()) {
                            cut.emplace(term.id(), term);
                            continue;
                        }
                        const bool free = atoms != nullptr
                            ? std::any_of(atoms->begin(), atoms->end(), [&](const Term &atom) {
                                  return atom.id() == term.id();
                              })
                            : (left.count(term.id()) != 0 && right.count(term.id()) != 0)
                                || repeated_in_lhs.contains(term.id());
                        if (free) {
                            cut.emplace(term.id(), terms_.mk_const(term.sort()));
                            continue;
                        }
                        const auto children = term.children();
                        if (!expanded) {
                            stack.emplace_back(term, true);
                            for (const auto &child : children) {
                                stack.emplace_back(child, false);
                            }
                            continue;
                        }
                        std::vector< Term > rebuilt;
                        bool changed = false;
                        for (const auto &child : children) {
                            rebuilt.push_back(cut.at(child.id()));
                            changed = changed || rebuilt.back().id() != child.id();
                        }
                        cut.emplace(
                            term.id(), changed ? terms_.mk_term(term.kind(), rebuilt, term.indices()) : term
                        );
                    }
                    return cut.at(root.id());
                };
                const Term l = rebuild(lhs);
                const Term r = rebuild(rhs);
                return terms_.mk_term(Kind::DISTINCT, { l, r });
            }

            bitwuzla::Result Ask(
                const Term &formula, Clock::time_point deadline, bool models, bitwuzla::Bitwuzla **kept
            ) {
                auto &slot = models ? solver_model_ : solver_check_;
                if (!slot) {
                    bitwuzla::Options options;
                    options.set(bitwuzla::Option::REWRITE_LEVEL, settings_.rewrite_level);
                    options.set(bitwuzla::Option::PRODUCE_MODELS, models);
                    slot = std::make_unique< bitwuzla::Bitwuzla >(terms_, options);
                }
                LemmaTerminator terminator(deadline, settings_.stop, settings_.cancel);
                slot->configure_terminator(&terminator);
                slot->push(1);
                slot->assert_formula(formula);
                const auto answer = slot->check_sat();
                slot->configure_terminator(nullptr);
                if (kept != nullptr && answer == bitwuzla::Result::SAT && models) {
                    *kept = slot.get();
                    // Caller reads the model immediately, then we pop on next Ask / via guard.
                    model_pushed_ = true;
                } else {
                    slot->pop(1);
                }
                return answer;
            }

            void ReleaseModelScope() {
                if (model_pushed_) {
                    model_pushed_ = false;
                    if (solver_model_) {
                        solver_model_->pop(1);
                    }
                }
            }

            // Sound algebraic equivalence check via CoBRA's `ProveEqualByRingNormalForm`
            // (sub-millisecond, zero SAT calls). Opaque subterms (e.g. `ITE`, `BV_ZERO_EXTEND`,
            // non-constant shifts) are abstracted as shared free variables by `Term::id()`,
            // making the check strictly stronger (100% sound in the UNSAT direction).
            static bool ProveByRing(const Term &lhs, const Term &rhs) {
                if (!lhs.sort().is_bv() || !rhs.sort().is_bv()) {
                    return false;
                }
                const unsigned w = static_cast< unsigned >(lhs.sort().bv_size());
                if (w == 0 || w > 64 || rhs.sort().bv_size() != w) {
                    return false;
                }
                std::unordered_map< uint64_t, uint32_t > vars;
                size_t budget = 256;
                const auto var_for = [&](uint64_t id) -> std::unique_ptr< Expr > {
                    auto [it, inserted] = vars.emplace(id, static_cast< uint32_t >(vars.size()));
                    return Expr::Variable(it->second);
                };
                const auto lower = [&](auto &self, const Term &t) -> std::unique_ptr< Expr > {
                    if (budget == 0) {
                        return nullptr;
                    }
                    --budget;
                    if (!t.sort().is_bv() || t.sort().bv_size() != w) {
                        return var_for(t.id());
                    }
                    if (t.is_value()) {
                        return Expr::Constant(ValueOf(t, w));
                    }
                    if (t.is_const()) {
                        return var_for(t.id());
                    }
                    Term sh_inner;
                    unsigned sh_amt = 0;
                    if (MatchConstShiftLeft(t, sh_inner, sh_amt)) {
                        auto inner = self(self, sh_inner);
                        return inner ? Expr::Mul(std::move(inner), Expr::Constant(uint64_t{ 1 } << sh_amt))
                                     : nullptr;
                    }
                    const auto ch = t.children();
                    switch (t.kind()) {
                        case Kind::BV_NOT: {
                            auto a = self(self, ch[0]);
                            return a ? Expr::BitwiseNot(std::move(a)) : nullptr;
                        }
                        case Kind::BV_NEG: {
                            auto a = self(self, ch[0]);
                            return a ? Expr::Negate(std::move(a)) : nullptr;
                        }
                        case Kind::BV_ADD: {
                            auto acc = self(self, ch[0]);
                            for (size_t k = 1; acc && k < ch.size(); ++k) {
                                auto b = self(self, ch[k]);
                                acc    = b ? Expr::Add(std::move(acc), std::move(b)) : nullptr;
                            }
                            return acc;
                        }
                        case Kind::BV_SUB: {
                            auto a = self(self, ch[0]);
                            auto b = a ? self(self, ch[1]) : nullptr;
                            return (a && b) ? Expr::Add(std::move(a), Expr::Negate(std::move(b))) : nullptr;
                        }
                        case Kind::BV_MUL: {
                            auto acc = self(self, ch[0]);
                            for (size_t k = 1; acc && k < ch.size(); ++k) {
                                auto b = self(self, ch[k]);
                                acc    = b ? Expr::Mul(std::move(acc), std::move(b)) : nullptr;
                            }
                            return acc;
                        }
                        case Kind::BV_AND: {
                            auto acc = self(self, ch[0]);
                            for (size_t k = 1; acc && k < ch.size(); ++k) {
                                auto b = self(self, ch[k]);
                                acc    = b ? Expr::BitwiseAnd(std::move(acc), std::move(b)) : nullptr;
                            }
                            return acc;
                        }
                        case Kind::BV_OR: {
                            auto acc = self(self, ch[0]);
                            for (size_t k = 1; acc && k < ch.size(); ++k) {
                                auto b = self(self, ch[k]);
                                acc    = b ? Expr::BitwiseOr(std::move(acc), std::move(b)) : nullptr;
                            }
                            return acc;
                        }
                        case Kind::BV_XOR: {
                            auto acc = self(self, ch[0]);
                            for (size_t k = 1; acc && k < ch.size(); ++k) {
                                auto b = self(self, ch[k]);
                                acc    = b ? Expr::BitwiseXor(std::move(acc), std::move(b)) : nullptr;
                            }
                            return acc;
                        }
                        case Kind::BV_SHR: {
                            if (ch.size() == 2 && ch[1].is_value()) {
                                const uint64_t k = ValueOf(ch[1], w);
                                if (k < w) {
                                    auto a = self(self, ch[0]);
                                    return a ? Expr::LogicalShr(std::move(a), static_cast< uint32_t >(k)) : nullptr;
                                }
                            }
                            return var_for(t.id());
                        }
                        default:
                            return var_for(t.id());
                    }
                };
                auto le = lower(lower, lhs);
                auto re = le ? lower(lower, rhs) : nullptr;
                if (!le || !re) {
                    return false;
                }
                return ProveEqualByRingNormalForm(*le, *re, w);
            }

            // A linear candidate is only ever asked with its atoms cut free: that
            // is the whole claim, and small, so what it cannot settle quickly is
            // not worth the rest of the budget.
            bitwuzla::Result Prove(const Term &lhs, const Term &rhs, bool linear) {
                const Term full = terms_.mk_term(Kind::DISTINCT, { lhs, rhs });
                if (linear) {
                    const Term over_atoms = Generalized(lhs, rhs, &linear_atoms_);
                    const auto oa_ch      = over_atoms.children();
                    if (oa_ch.size() == 2 && ProveByRing(oa_ch[0], oa_ch[1])) {
                        ++counters_.generalized;
                        return bitwuzla::Result::UNSAT;
                    }
                    const auto answer =
                        Ask(over_atoms, std::min(settings_.deadline, Clock::now() + kLinearBudget), false, nullptr);
                    if (answer == bitwuzla::Result::UNSAT) {
                        ++counters_.generalized;
                        return answer;
                    }
                    return bitwuzla::Result::UNKNOWN;
                }
                const Term general = Generalized(lhs, rhs);
                const auto g_ch    = general.children();
                if (g_ch.size() == 2 && ProveByRing(g_ch[0], g_ch[1])) {
                    ++counters_.generalized;
                    return bitwuzla::Result::UNSAT;
                }
                if (general.id() != full.id()) {
                    const auto answer =
                        Ask(general, std::min(settings_.deadline, Clock::now() + kGeneralizedBudget), false, nullptr);
                    if (answer == bitwuzla::Result::UNSAT) {
                        ++counters_.generalized;
                        return answer;
                    }
                    if (Stopped()) {
                        return bitwuzla::Result::UNKNOWN;
                    }
                }
                const bool models = counterexamples_ < kMaxCounterexamples;
                bitwuzla::Bitwuzla *solver = nullptr;
                const auto lemma_deadline  =
                    std::min(settings_.deadline, Clock::now() + std::chrono::milliseconds(30));
                const auto answer          = Ask(full, lemma_deadline, models, &solver);
                if (answer == bitwuzla::Result::SAT && models && solver != nullptr) {
                    AddCounterexample(*solver);
                }
                ReleaseModelScope();
                return answer;
            }

            bitwuzla::TermManager &terms_;
            const SweepSettings &settings_;
            SweepCounters &counters_;
            std::vector< Node > nodes_;
            std::unordered_map< uint64_t, uint32_t > index_;
            std::vector< std::vector< uint64_t > > values_; // per node: samples, scratch, counterexamples
            std::vector< Term > rebuilt_;
            // The atoms the last linear candidate was read over (`Prove`).
            std::vector< Term > linear_atoms_;
            std::vector< uint32_t > shift1_nodes_;
            std::unordered_map< uint64_t, std::vector< uint32_t > > shift1_by_arg_;
            std::unordered_map< uint64_t, std::optional< std::vector< uint32_t > > > support_;
            std::unordered_map< uint64_t, bool > arithmetic_;
            std::unique_ptr< bitwuzla::Bitwuzla > solver_check_;
            std::unique_ptr< bitwuzla::Bitwuzla > solver_model_;
            bool model_pushed_ = false;
            std::mt19937_64 random_{ 0x5eedC0B7A };
            unsigned counterexamples_ = 0;
            mutable std::vector< uint64_t > operands_; // `Evaluate`'s
            mutable std::vector< unsigned > widths_;
        };

    } // namespace

    std::vector< bitwuzla::Term > SweepFormula(
        bitwuzla::TermManager &terms, const std::vector< bitwuzla::Term > &assertions,
        const SweepSettings &settings, SweepCounters *counters
    ) {
        SweepCounters local;
        Sweeper sweeper(terms, settings, counters != nullptr ? *counters : local);
        return sweeper.Run(assertions);
    }

    std::optional< std::vector< uint64_t > >
    SimulateTerm(bitwuzla::TermManager &terms, const bitwuzla::Term &term) {
        const SweepSettings settings;
        SweepCounters counters;
        Sweeper sweeper(terms, settings, counters);
        return sweeper.Values(term);
    }

    std::optional< std::vector< uint64_t > > EvaluateTerm(
        bitwuzla::TermManager &terms, const bitwuzla::Term &term,
        const std::vector< std::unordered_map< uint64_t, uint64_t > > &inputs
    ) {
        const SweepSettings settings;
        SweepCounters counters;
        Sweeper sweeper(terms, settings, counters);
        return sweeper.Values(term, inputs);
    }

} // namespace cobra
