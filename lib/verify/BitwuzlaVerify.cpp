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
                            if (auto product = EncodeConstantProduct(
                                    tm, operand, factor, bitwidth, encoding,
                                    products != nullptr && products->Shared(operand, factor, bitwidth)
                                ))
                            {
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
                auto term = EncodeConstantProduct(
                                tm, product, coeffs[i], bitwidth, encoding,
                                products != nullptr && products->Shared(product, coeffs[i], bitwidth)
                )
                                .value_or(tm.mk_term(bitwuzla::Kind::BV_MUL, { coeff, product }));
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

        bitwuzla::Options BuildOptions(const Z3VerificationSettings &settings) {
            bitwuzla::Options options;
            // Models are only read on the SAT path, where they carry the
            // counterexample the caller reports.
            options.set(bitwuzla::Option::PRODUCE_MODELS, true);
            // Deliberately no ABSTRACTION_INC_BITBLAST here. It changes the
            // answers Bitwuzla gives for these multiplication-heavy equivalence
            // proofs, which lets unsound simplifications through.
            if (settings.timeout_ms > 0) {
                options.set(bitwuzla::Option::TIME_LIMIT_PER, settings.timeout_ms);
            }
            options.set(bitwuzla::Option::REWRITE_LEVEL, static_cast< uint64_t >(settings.rewrite_level));
            return options;
        }

        // Assert lhs != rhs: UNSAT means no input separates the two expressions,
        // so they agree on every bitvector.
        Z3VerifyResult CheckDisequality(
            bitwuzla::TermManager &tm, const bitwuzla::Term &lhs, const bitwuzla::Term &rhs,
            const std::vector< bitwuzla::Term > &var_terms,
            const std::vector< std::string > &var_names, const Z3VerificationSettings &settings
        ) {
            bitwuzla::Bitwuzla solver(tm, BuildOptions(settings));
            solver.assert_formula(tm.mk_term(bitwuzla::Kind::DISTINCT, { lhs, rhs }));

            // Printed before solving: afterwards Bitwuzla prints the formula its
            // preprocessing left, which is not the question that was asked.
            const std::string kFormula = DumpEnabled() ? PrintFormula(solver) : std::string{};
            const auto kStart     = std::chrono::steady_clock::now();
            const auto kStatus    = solver.check_sat();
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
                result.equivalent = false;
                std::ostringstream ss;
                for (size_t v = 0; v < var_terms.size(); ++v) {
                    if (v != 0) {
                        ss << ' ';
                    }
                    ss << var_names[v] << " = " << solver.get_value(var_terms[v]);
                }
                result.counterexample = ss.str();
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

        auto key =
            CoeffQueryKey(cob_coeffs, simplified, var_names, num_vars, bitwidth, settings);
        if (const auto cached = Cache().Find(key, settings.unknown_result_mode)) {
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

        return Cache().Insert(
            std::move(key),
            CheckDisequality(tm, original, simpl, var_terms, var_names, settings)
        );
    }

    Z3VerifyResult Z3VerifyExprs(
        const Expr &original, const Expr &simplified,
        const std::vector< std::string > &var_names, uint32_t bitwidth,
        Z3VerificationSettings settings
    ) {
        using namespace verify_detail;

        auto key = ExprQueryKey(original, simplified, var_names, bitwidth, settings);
        if (const auto cached = Cache().Find(key, settings.unknown_result_mode)) {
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

        return Cache().Insert(
            std::move(key), CheckDisequality(tm, lhs, rhs, var_terms, var_names, settings)
        );
    }

} // namespace cobra
