// Bitwuzla implementation of the verification API declared in Z3Verifier.h.
//
// This is an alternative to Z3Verifier.cpp: the build compiles exactly one of
// the two into cobra-verify, so both provide the same Z3Verify/Z3VerifyExprs
// entry points. Bitwuzla is preferred when the superbuild provides it because
// it discharges these bitvector queries faster; Z3 remains the fallback.
#include "VerifyCache.h"
#include "cobra/verify/ConstantProduct.h"
#include "cobra/core/Expr.h"
#include "cobra/verify/Z3Verifier.h"
#include <bitwuzla/cpp/bitwuzla.h>
#include <atomic>
#include <chrono>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <cstddef>
#include <cstdint>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>

namespace cobra {

    namespace {

        // Expr keeps every literal in a uint64_t regardless of the width it is
        // interpreted at, so a negative constant reaches us sign-extended to 64
        // bits. Z3 truncates such a value silently; Bitwuzla rejects it outright,
        // so the wrap has to be made explicit here.
        bitwuzla::Term BvValue(bitwuzla::TermManager &tm, uint32_t bitwidth, uint64_t value) {
            const uint64_t kMask =
                bitwidth >= 64 ? ~uint64_t{ 0 } : ((uint64_t{ 1 } << bitwidth) - 1);
            return tm.mk_bv_value_uint64(tm.mk_bv_sort(bitwidth), value & kMask);
        }

        // `products`, when given, notes every product by a constant and builds the
        // ones it says are shared on one product (cobra/verify/ConstantProduct.h).
        bitwuzla::Term BuildSmtExpr(
            bitwuzla::TermManager &tm, const Expr &expr,
            const std::vector< bitwuzla::Term > &var_terms, uint32_t bitwidth,
            ConstantProducts *products = nullptr,
            ConstantProductEncoding encoding = ConstantProductEncoding::kRelated
        ) {
            const auto kBinary = [&](bitwuzla::Kind kind) {
                return tm.mk_term(
                    kind,
                    { BuildSmtExpr(tm, *expr.children[0], var_terms, bitwidth, products, encoding),
                      BuildSmtExpr(tm, *expr.children[1], var_terms, bitwidth, products, encoding) }
                );
            };
            const auto kUnary = [&](bitwuzla::Kind kind) {
                return tm.mk_term(
                    kind, { BuildSmtExpr(tm, *expr.children[0], var_terms, bitwidth, products, encoding) }
                );
            };

            switch (expr.kind) {
                case Expr::Kind::kConstant:
                    return BvValue(tm, bitwidth, expr.constant_val);
                case Expr::Kind::kVariable:
                    return var_terms[expr.var_index];
                case Expr::Kind::kAdd:
                    return kBinary(bitwuzla::Kind::BV_ADD);
                case Expr::Kind::kMul:
                    // A product by a constant as the shifts it is (cobra/verify/ConstantProduct.h).
                    for (unsigned side = 0; side < 2; ++side) {
                        if (expr.children[side]->kind == Expr::Kind::kConstant) {
                            const auto operand =
                                BuildSmtExpr(tm, *expr.children[1 - side], var_terms, bitwidth, products, encoding);
                            const uint64_t factor = expr.children[side]->constant_val;
                            if (products != nullptr) {
                                products->Note(operand, factor, bitwidth);
                            }
                            auto product = products != nullptr
                                ? products->Encode(tm, operand, factor, bitwidth, encoding)
                                : EncodeConstantProduct(tm, operand, factor, bitwidth, encoding, false);
                            if (product) {
                                return *product;
                            }
                        }
                    }
                    return kBinary(bitwuzla::Kind::BV_MUL);
                case Expr::Kind::kAnd:
                    return kBinary(bitwuzla::Kind::BV_AND);
                case Expr::Kind::kOr:
                    return kBinary(bitwuzla::Kind::BV_OR);
                case Expr::Kind::kXor:
                    return kBinary(bitwuzla::Kind::BV_XOR);
                case Expr::Kind::kNot:
                    return kUnary(bitwuzla::Kind::BV_NOT);
                case Expr::Kind::kNeg:
                    return kUnary(bitwuzla::Kind::BV_NEG);
                // Comparisons are 0/1 valued, so the boolean result is
                // widened back to the expression's bitvector sort.
                case Expr::Kind::kCmpEq:
                case Expr::Kind::kCmpUlt:
                case Expr::Kind::kCmpSlt: {
                    const auto kKind = expr.kind == Expr::Kind::kCmpEq
                        ? bitwuzla::Kind::EQUAL
                        : (expr.kind == Expr::Kind::kCmpUlt ? bitwuzla::Kind::BV_ULT
                                                            : bitwuzla::Kind::BV_SLT);
                    auto cmp         = tm.mk_term(
                        kKind,
                        { BuildSmtExpr(tm, *expr.children[0], var_terms, bitwidth, products, encoding),
                                  BuildSmtExpr(tm, *expr.children[1], var_terms, bitwidth, products, encoding) }
                    );
                    return tm.mk_term(
                        bitwuzla::Kind::ITE,
                        { cmp, BvValue(tm, bitwidth, 1), BvValue(tm, bitwidth, 0) }
                    );
                }
                case Expr::Kind::kShr: {
                    // For kShr, constant_val carries the shift amount. A shift by
                    // the width or more is 0, as everywhere else an Expr is read
                    // (`ModShr`); the amount as a `bitwidth`-bit value would wrap
                    // round past 2^bitwidth instead.
                    if (expr.constant_val >= bitwidth) {
                        return BvValue(tm, bitwidth, 0);
                    }
                    auto operand = BuildSmtExpr(tm, *expr.children[0], var_terms, bitwidth, products, encoding);
                    auto amount  = BvValue(tm, bitwidth, expr.constant_val);
                    return tm.mk_term(bitwuzla::Kind::BV_SHR, { operand, amount });
                }
            }
            return BvValue(tm, bitwidth, 0); // unreachable
        }

        // Build the expression from CoB coefficients: sum over all subsets S of
        // variables of coeffs[S] * AND(vars in S). Index i encodes subset S as a
        // bitmask, so popcount(i)==0 is the constant, popcount(i)==1 is a single
        // variable, and popcount(i)>=2 is an AND-product of multiple variables.
        bitwuzla::Term BuildOriginalFromCoeffs(
            bitwuzla::TermManager &tm, const std::vector< uint64_t > &coeffs,
            const std::vector< bitwuzla::Term > &var_terms, uint32_t num_vars, uint32_t bitwidth,
            ConstantProducts *products = nullptr,
            ConstantProductEncoding encoding = ConstantProductEncoding::kRelated
        ) {
            auto result = BvValue(tm, bitwidth, coeffs[0]);

            const size_t kLen = 1ULL << num_vars;
            for (size_t i = 1; i < kLen; ++i) {
                if (coeffs[i] == 0) {
                    continue;
                }

                // Build AND-product of all variables whose bits are set in i
                bool have_product = false;
                bitwuzla::Term product;
                for (uint32_t v = 0; v < num_vars; ++v) {
                    if ((i & (1ULL << v)) == 0u) {
                        continue;
                    }
                    if (!have_product) {
                        product      = var_terms[v];
                        have_product = true;
                    } else {
                        product = tm.mk_term(bitwuzla::Kind::BV_AND, { product, var_terms[v] });
                    }
                }

                auto coeff = BvValue(tm, bitwidth, coeffs[i]);
                if (products != nullptr) {
                    products->Note(product, coeffs[i], bitwidth);
                }
                auto encoded = products != nullptr
                    ? products->Encode(tm, product, coeffs[i], bitwidth, encoding)
                    : EncodeConstantProduct(tm, product, coeffs[i], bitwidth, encoding, false);
                auto term = encoded.value_or(tm.mk_term(bitwuzla::Kind::BV_MUL, { coeff, product }));
                result     = tm.mk_term(bitwuzla::Kind::BV_ADD, { result, term });
            }
            return result;
        }

        // With `SMT_QUERY_DUMP` set to a directory, every query is written to
        // `<dir>/cobra/<n>.smt2` with a header naming the answer and the time it
        // took - the same corpus format the host writes for its own solvers, so
        // strategies can be compared offline on the queries a run really poses.
        const std::string &DumpDirectory() {
            static const std::string directory = [] {
                const char *where = std::getenv("SMT_QUERY_DUMP");
                if (where == nullptr || *where == '\0') {
                    return std::string{};
                }
                std::filesystem::create_directories(std::string(where) + "/cobra");
                return std::string(where) + "/cobra";
            }();
            return directory;
        }

        bool DumpEnabled() { return !DumpDirectory().empty(); }

        std::string PrintFormula(const bitwuzla::Bitwuzla &solver) {
            std::ostringstream out;
            solver.print_formula(out, "smt2");
            return out.str();
        }

        void DumpQuery(
            const std::string &formula, const Z3VerificationSettings &settings,
            bitwuzla::Result status, std::chrono::steady_clock::duration elapsed
        ) {
            const std::string &directory = DumpDirectory();
            if (directory.empty()) {
                return;
            }
            static std::atomic< uint64_t > sequence{ 0 };
            std::ofstream out(directory + "/" + std::to_string(++sequence) + ".smt2");
            const char *answer = status == bitwuzla::Result::SAT     ? "sat"
                               : status == bitwuzla::Result::UNSAT ? "unsat"
                                                                   : "unknown";
            out << "; site cobra\n; method equivalence\n; budget-ms " << settings.timeout_ms
                << "\n; answer " << answer << "\n; microseconds "
                << std::chrono::duration_cast< std::chrono::microseconds >(elapsed).count() << "\n";
            out << formula;
        }

        class CancelTerminator final : public bitwuzla::Terminator
        {
          public:
            explicit CancelTerminator(const std::atomic< bool > *cancel) : cancel_(cancel) {}
            bool terminate() override {
                return cancel_ != nullptr && cancel_->load(std::memory_order_relaxed);
            }

          private:
            const std::atomic< bool > *cancel_;
        };

        // True when at least one wide (>=33-bit) BV_MUL exists in `(lhs, rhs)` and every
        // wide BV_MUL has a constant operand (constant-product multiplication). Bitwuzla's
        // default ABSTRACTION_BV_MUL wastes CEGAR refinement loops on 64-bit constant
        // products before falling back to bit-blasting; disabling it goes straight to the
        // optimized constant-multiplier circuit.
        bool OnlyWideConstantProducts(const bitwuzla::Term &lhs, const bitwuzla::Term &rhs) {
            std::unordered_set< uint64_t > seen;
            std::vector< bitwuzla::Term > work{ lhs, rhs };
            bool saw_wide_const_mul = false;
            while (!work.empty()) {
                bitwuzla::Term cur = std::move(work.back());
                work.pop_back();
                if (!seen.insert(cur.id()).second) {
                    continue;
                }
                if (cur.kind() == bitwuzla::Kind::BV_MUL && cur.sort().bv_size() >= 33
                    && cur.num_children() == 2)
                {
                    if (cur[0].is_value() || cur[1].is_value()) {
                        saw_wide_const_mul = true;
                    } else {
                        return false;
                    }
                }
                for (size_t i = 0; i < cur.num_children(); ++i) {
                    work.push_back(cur[i]);
                }
            }
            return saw_wide_const_mul;
        }

        bitwuzla::Options BuildOptions(
            const Z3VerificationSettings &settings, uint64_t override_timeout_ms = 0,
            bool disable_bv_mul_abstraction = false
        ) {
            bitwuzla::Options options;
            options.set(bitwuzla::Option::PRODUCE_MODELS, false);
            if (disable_bv_mul_abstraction) {
                options.set(bitwuzla::Option::ABSTRACTION_BV_MUL, false);
            }
            // Deliberately no ABSTRACTION_INC_BITBLAST here. It changes the
            // answers Bitwuzla gives for these multiplication-heavy equivalence
            // proofs, which lets unsound simplifications through.
            const uint64_t limit = override_timeout_ms > 0 ? override_timeout_ms : settings.timeout_ms;
            if (limit > 0) {
                options.set(bitwuzla::Option::TIME_LIMIT_PER, limit);
            }
            options.set(bitwuzla::Option::REWRITE_LEVEL, static_cast< uint64_t >(settings.rewrite_level));
            return options;
        }

        // Sound uninterpreted-product abstraction with low-k-bit congruence:
        // replaces every SHARED (occurring >= 2 times across `lhs` and `rhs`)
        // >=17-bit BV_MUL with a fresh uninterpreted bitvector variable constrained
        // to agree with the real product on its low `k = min(8, width)` bits.
        // Abstracting single-use BV_MULs leaves their upper bits unconstrained and
        // almost always produces a spurious SAT, so we only run when at least one
        // wide BV_MUL is shared across `(lhs, rhs)` and the query has >= 50 ms budget.
        bool TryProveByProductAbstraction(
            bitwuzla::TermManager &tm, const bitwuzla::Term &lhs, const bitwuzla::Term &rhs,
            const Z3VerificationSettings &settings
        ) {
            if (settings.timeout_ms > 0 && settings.timeout_ms < 50) {
                return false;
            }
            // Count parent-reference occurrences of each >=17-bit BV_MUL in `(lhs, rhs)`.
            std::unordered_map< uint64_t, uint32_t > mul_uses;
            std::unordered_set< uint64_t > visited;
            std::vector< bitwuzla::Term > stack;
            stack.push_back(lhs);
            stack.push_back(rhs);
            while (!stack.empty()) {
                auto t = std::move(stack.back());
                stack.pop_back();
                if (t.kind() == bitwuzla::Kind::BV_MUL && t.sort().is_bv() && t.sort().bv_size() >= 17) {
                    ++mul_uses[t.id()];
                }
                if (!visited.insert(t.id()).second) {
                    continue;
                }
                for (const auto &c : t.children()) {
                    stack.push_back(c);
                }
            }
            bool any_shared_mul = false;
            for (const auto &[id, count] : mul_uses) {
                if (count >= 2) {
                    any_shared_mul = true;
                    break;
                }
            }
            if (!any_shared_mul) {
                return false;
            }

            std::unordered_map< uint64_t, bitwuzla::Term > memo;
            std::vector< bitwuzla::Term > constraints;
            uint32_t fresh_id = 0;

            auto abstract_term = [&](auto &self, const bitwuzla::Term &t) -> bitwuzla::Term {
                const auto it = memo.find(t.id());
                if (it != memo.end()) {
                    return it->second;
                }
                const auto children = t.children();
                std::vector< bitwuzla::Term > mapped;
                mapped.reserve(children.size());
                bool any_changed = false;
                for (const auto &c : children) {
                    auto mc = self(self, c);
                    if (mc.id() != c.id()) {
                        any_changed = true;
                    }
                    mapped.push_back(std::move(mc));
                }
                if (t.kind() == bitwuzla::Kind::BV_MUL && t.sort().is_bv() && t.sort().bv_size() >= 17) {
                    const auto mit = mul_uses.find(t.id());
                    if (mit != mul_uses.end() && mit->second >= 2) {
                        const uint32_t w    = static_cast< uint32_t >(t.sort().bv_size());
                        const uint32_t k    = std::min< uint32_t >(8, w);
                        auto fresh          = tm.mk_const(t.sort(), "__pabs_" + std::to_string(fresh_id++));
                        const auto lo_fresh = tm.mk_term(bitwuzla::Kind::BV_EXTRACT, { fresh }, { k - 1, 0 });
                        const auto lo_a     = tm.mk_term(bitwuzla::Kind::BV_EXTRACT, { mapped[0] }, { k - 1, 0 });
                        const auto lo_b     = tm.mk_term(bitwuzla::Kind::BV_EXTRACT, { mapped[1] }, { k - 1, 0 });
                        const auto lo_prod  = tm.mk_term(bitwuzla::Kind::BV_MUL, { lo_a, lo_b });
                        constraints.push_back(tm.mk_term(bitwuzla::Kind::EQUAL, { lo_fresh, lo_prod }));
                        memo.emplace(t.id(), fresh);
                        return fresh;
                    }
                }
                bitwuzla::Term out = t;
                if (any_changed) {
                    const auto indices = t.indices();
                    out = indices.empty() ? tm.mk_term(t.kind(), mapped)
                                          : tm.mk_term(t.kind(), mapped, indices);
                }
                memo.emplace(t.id(), out);
                return out;
            };

            const auto alhs = abstract_term(abstract_term, lhs);
            const auto arhs = abstract_term(abstract_term, rhs);
            if (constraints.empty()) {
                return false;
            }
            const uint64_t abs_budget = settings.timeout_ms > 0
                ? std::min< uint64_t >(15, std::max< uint64_t >(5, settings.timeout_ms / 20))
                : 15;
            bitwuzla::Bitwuzla solver(tm, BuildOptions(settings, abs_budget));
            CancelTerminator cancel_term(settings.cancel);
            if (settings.cancel != nullptr) {
                solver.configure_terminator(&cancel_term);
            }
            for (const auto &c : constraints) {
                solver.assert_formula(c);
            }
            solver.assert_formula(tm.mk_term(bitwuzla::Kind::DISTINCT, { alhs, arhs }));
            const auto status = solver.check_sat();
            if (settings.cancel != nullptr) {
                solver.configure_terminator(nullptr);
            }
            return status == bitwuzla::Result::UNSAT;
        }

        // Assert lhs != rhs: UNSAT means no input separates the two expressions,
        // so they agree on every bitvector.
        Z3VerifyResult CheckDisequality(
            bitwuzla::TermManager &tm, const bitwuzla::Term &lhs, const bitwuzla::Term &rhs,
            const std::vector< bitwuzla::Term > &var_terms,
            const std::vector< std::string > &var_names, const Z3VerificationSettings &settings
        ) {
            (void) var_terms;
            (void) var_names;
            if (settings.cancel != nullptr && settings.cancel->load(std::memory_order_relaxed)) {
                Z3VerifyResult cancelled;
                cancelled.unknown        = true;
                cancelled.counterexample = "Bitwuzla cancelled";
                return cancelled;
            }
            if (!DumpEnabled() && TryProveByProductAbstraction(tm, lhs, rhs, settings)) {
                Z3VerifyResult proved;
                proved.equivalent = true;
                return proved;
            }
            if (settings.cancel != nullptr && settings.cancel->load(std::memory_order_relaxed)) {
                Z3VerifyResult cancelled;
                cancelled.unknown        = true;
                cancelled.counterexample = "Bitwuzla cancelled";
                return cancelled;
            }
            const bool only_const_muls = OnlyWideConstantProducts(lhs, rhs);
            bitwuzla::Bitwuzla solver(tm, BuildOptions(settings, 0, only_const_muls));
            CancelTerminator cancel_term(settings.cancel);
            if (settings.cancel != nullptr) {
                solver.configure_terminator(&cancel_term);
            }
            solver.assert_formula(tm.mk_term(bitwuzla::Kind::DISTINCT, { lhs, rhs }));

            // Printed before solving: afterwards Bitwuzla prints the formula its
            // preprocessing left, which is not the question that was asked.
            const std::string kFormula = DumpEnabled() ? PrintFormula(solver) : std::string{};
            const auto kStart     = std::chrono::steady_clock::now();
            const auto kStatus    = solver.check_sat();
            if (settings.cancel != nullptr) {
                solver.configure_terminator(nullptr);
            }
            const auto kElapsed   = std::chrono::steady_clock::now() - kStart;
            const auto kElapsedMs =
                std::chrono::duration_cast< std::chrono::milliseconds >(kElapsed).count();
            DumpQuery(kFormula, settings, kStatus, kElapsed);

            Z3VerifyResult result;

            if (kStatus == bitwuzla::Result::UNSAT) {
                result.equivalent = true;
                return result;
            }

            if (kStatus == bitwuzla::Result::SAT) {
                result.equivalent     = false;
                result.counterexample = "distinct (SAT)";
                return result;
            }

            result.unknown   = true;
            // Bitwuzla reports no reason for UNKNOWN, so infer the time limit
            // from how long the check actually ran.
            result.timed_out = settings.timeout_ms > 0
                && kElapsedMs >= static_cast< long long >(settings.timeout_ms);
            result.equivalent =
                settings.unknown_result_mode == Z3UnknownResultMode::kTreatAsEquivalent;
            result.counterexample = result.timed_out ? "Bitwuzla returned unknown: timeout"
                                                     : "Bitwuzla returned unknown";
            return result;
        }

        std::vector< bitwuzla::Term > MakeVars(
            bitwuzla::TermManager &tm, const std::vector< std::string > &var_names,
            size_t count, uint32_t bitwidth
        ) {
            const auto kSort = tm.mk_bv_sort(bitwidth);
            std::vector< bitwuzla::Term > vars;
            vars.reserve(count);
            for (size_t v = 0; v < count; ++v) {
                vars.push_back(tm.mk_const(kSort, var_names[v]));
            }
            return vars;
        }

    } // namespace

    Z3VerifyResult Z3Verify(
        const std::vector< uint64_t > &cob_coeffs, const Expr &simplified,
        const std::vector< std::string > &var_names, uint32_t num_vars, uint32_t bitwidth,
        Z3VerificationSettings settings
    ) {
        using namespace verify_detail;

        auto def_key = DefiniteCoeffQueryKey(cob_coeffs, simplified, num_vars, bitwidth);
        auto key     = CoeffQueryKey(cob_coeffs, simplified, var_names, num_vars, bitwidth, settings);
        if (const auto cached = Cache().Find(def_key, key, settings.unknown_result_mode)) {
            return *cached;
        }

        bitwuzla::TermManager tm;
        auto var_terms = MakeVars(tm, var_names, num_vars, bitwidth);

        // Built once more, products of one value by related constants shared,
        // when the first build met any (cobra/verify/ConstantProduct.h).
        const auto encoding = settings.constant_products;
        ConstantProducts products;
        auto original = BuildOriginalFromCoeffs(tm, cob_coeffs, var_terms, num_vars, bitwidth, &products, encoding);
        auto simpl    = BuildSmtExpr(tm, simplified, var_terms, bitwidth, &products, encoding);
        if (encoding == ConstantProductEncoding::kRelated && products.Related()) {
            products.Share();
            original = BuildOriginalFromCoeffs(tm, cob_coeffs, var_terms, num_vars, bitwidth, &products, encoding);
            simpl    = BuildSmtExpr(tm, simplified, var_terms, bitwidth, &products, encoding);
        }

        auto res = CheckDisequality(tm, original, simpl, var_terms, var_names, settings);
        if (res.unknown && settings.cancel != nullptr && settings.cancel->load(std::memory_order_relaxed)) {
            return res;
        }
        return Cache().Insert(std::move(def_key), std::move(key), std::move(res));
    }

    Z3VerifyResult Z3VerifyExprs(
        const Expr &original, const Expr &simplified,
        const std::vector< std::string > &var_names, uint32_t bitwidth,
        Z3VerificationSettings settings
    ) {
        using namespace verify_detail;

        auto def_key = DefiniteExprQueryKey(original, simplified, var_names.size(), bitwidth);
        auto key     = ExprQueryKey(original, simplified, var_names, bitwidth, settings);
        if (const auto cached = Cache().Find(def_key, key, settings.unknown_result_mode)) {
            return *cached;
        }

        bitwuzla::TermManager tm;
        auto var_terms = MakeVars(tm, var_names, var_names.size(), bitwidth);

        const auto encoding = settings.constant_products;
        ConstantProducts products;
        auto lhs = BuildSmtExpr(tm, original, var_terms, bitwidth, &products, encoding);
        auto rhs = BuildSmtExpr(tm, simplified, var_terms, bitwidth, &products, encoding);
        if (encoding == ConstantProductEncoding::kRelated && products.Related()) {
            products.Share();
            lhs = BuildSmtExpr(tm, original, var_terms, bitwidth, &products, encoding);
            rhs = BuildSmtExpr(tm, simplified, var_terms, bitwidth, &products, encoding);
        }

        auto res = CheckDisequality(tm, lhs, rhs, var_terms, var_names, settings);
        if (res.unknown && settings.cancel != nullptr && settings.cancel->load(std::memory_order_relaxed)) {
            return res;
        }
        return Cache().Insert(std::move(def_key), std::move(key), std::move(res));
    }

} // namespace cobra
