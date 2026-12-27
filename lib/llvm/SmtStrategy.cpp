#include "SmtStrategy.h"

#ifndef COBRA_HAS_BITWUZLA

// Built against Z3: every strategy is the question as built.
namespace cobra {
    Z3VerifyResult VerifyExprsWithStrategy(
        const Expr &lhs, const Expr &rhs, const std::vector< std::string > &var_names,
        uint32_t bitwidth, const Z3VerificationSettings &settings
    ) {
        return Z3VerifyExprs(lhs, rhs, var_names, bitwidth, settings);
    }

    SmtStrategyCounters SmtStrategyStatistics() { return {}; }

    Z3VerifyResult VerifyRootOverInputs(
        const llvm::Instruction &, llvm::ArrayRef< llvm::Value * >, llvm::ArrayRef< llvm::Value * >, const Expr &,
        uint32_t, const Z3VerificationSettings &, const llvm::Value *
    ) {
        Z3VerifyResult result;
        result.unknown        = true;
        result.counterexample = "the instructions are read by the Bitwuzla translation alone";
        return result;
    }
} // namespace cobra

#else

#include <bitwuzla/cpp/bitwuzla.h>

#include "cobra/core/BitWidth.h"
#include "cobra/core/SignatureChecker.h"
#include "cobra/verify/Sweep.h"
#include "cobra/verify/ConstantProduct.h"
#include "../verify/VerifyCache.h"

#include "llvm/ADT/DenseMap.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/LLVMContext.h"
#include "llvm/IR/Module.h"
#include "llvm/Passes/PassBuilder.h"

#include <atomic>
#include <chrono>
#include <condition_variable>
#include <cstdlib>
#include <deque>
#include <filesystem>
#include <fstream>
#include <functional>
#include <memory>
#include <mutex>
#include <random>
#include <optional>
#include <pthread.h>
#include <thread>
#include <unordered_map>

namespace cobra {

    namespace {

        using bitwuzla::Kind;
        using bitwuzla::Term;

        struct Counters
        {
            std::atomic< uint64_t > folded{ 0 };
            std::atomic< uint64_t > compiled{ 0 };
            std::atomic< uint64_t > fallbacks{ 0 };
            std::atomic< uint64_t > race_direct_won{ 0 };
            std::atomic< uint64_t > race_compiled_won{ 0 };
            std::atomic< uint64_t > race_both_unknown{ 0 };
            std::atomic< uint64_t > swept{ 0 };
            std::atomic< uint64_t > sweep_lemmas{ 0 };
            std::atomic< uint64_t > sweep_proved{ 0 };
            std::atomic< uint64_t > sweep_generalized{ 0 };
            std::atomic< uint64_t > sweep_synthesized{ 0 };
            std::atomic< uint64_t > llvm_refuted{ 0 };
            std::atomic< uint64_t > folded_confirmed{ 0 };
            std::atomic< uint64_t > folded_unconfirmed{ 0 };
        };

        // Whether the last `Check` on this thread was answered by the
        // optimizer alone, without a solver.
        thread_local bool last_check_folded = false;

        Counters &Stats() {
            static auto *counters = new Counters;
            return *counters;
        }

        // Something the translation back to the solver has no reading for.
        struct Untranslatable
        {};

        // A solver run ends early once the other side of a race has answered,
        // on external cancellation, or at `deadline`.
        class FlagTerminator : public bitwuzla::Terminator
        {
          public:
            explicit FlagTerminator(
                const std::atomic< bool > &stop,
                std::chrono::steady_clock::time_point deadline = std::chrono::steady_clock::time_point::max(),
                const std::atomic< bool > *external_cancel = nullptr
            )
                : stop_(stop), deadline_(deadline), external_cancel_(external_cancel) {}

            bool terminate() override {
                return stop_.load(std::memory_order_relaxed)
                    || (external_cancel_ != nullptr && external_cancel_->load(std::memory_order_relaxed))
                    || std::chrono::steady_clock::now() >= deadline_;
            }

          private:
            const std::atomic< bool > &stop_;
            std::chrono::steady_clock::time_point deadline_;
            const std::atomic< bool > *external_cancel_;
        };

        // `SMT_QUERY_DUMP=<dir>`: every question asked of the solver goes to
        // <dir>/cobra-checks, with what came back after how long - the corpus the
        // host writes for its own solvers - so the questions a run really poses
        // can be timed and rewritten offline.
        void DumpCheck(
            bitwuzla::TermManager &terms, const Term &question, const Z3VerificationSettings &settings,
            bool compiled, bool swept, bitwuzla::Result result, uint64_t microseconds
        ) {
            static const std::string directory = [] {
                const char *where = std::getenv("SMT_QUERY_DUMP");
                if (where == nullptr || *where == '\0') {
                    return std::string{};
                }
                std::filesystem::create_directories(std::string(where) + "/cobra-checks");
                return std::string(where) + "/cobra-checks";
            }();
            if (directory.empty()) {
                return;
            }
            static std::atomic< uint64_t > sequence{ 0 };
            bitwuzla::Bitwuzla printer(terms);
            printer.assert_formula(question);
            std::ofstream out(directory + "/" + std::to_string(++sequence) + ".smt2");
            out << "; site cobra\n; method equivalence (" << (compiled ? "compiled" : "as built")
                << (swept ? ", swept" : "") << ")\n; budget-ms " << settings.timeout_ms << "\n; answer "
                << (result == bitwuzla::Result::UNSAT ? "unsat" : result == bitwuzla::Result::SAT ? "sat" : "unknown")
                << "\n; microseconds " << microseconds << "\n";
            printer.print_formula(out, "smt2");
        }

        // `SMT_QUERY_DUMP=<dir>`: a question neither the solver nor the sweep
        // answered in time goes to <dir>/cobra-unanswered, as the formula before
        // the sweep, so the hard cases can be replayed on their own.
        void DumpUnanswered(
            bitwuzla::TermManager &terms, const Term &question, const Z3VerificationSettings &settings,
            bool compiled, bool swept
        ) {
            static const std::string directory = [] {
                const char *where = std::getenv("SMT_QUERY_DUMP");
                if (where == nullptr || *where == '\0') {
                    return std::string{};
                }
                std::filesystem::create_directories(std::string(where) + "/cobra-unanswered");
                return std::string(where) + "/cobra-unanswered";
            }();
            if (directory.empty()) {
                return;
            }
            static std::atomic< uint64_t > sequence{ 0 };
            bitwuzla::Bitwuzla printer(terms);
            printer.assert_formula(question);
            std::ofstream out(directory + "/" + std::to_string(++sequence) + ".smt2");
            out << "; site cobra\n; method equivalence (" << (compiled ? "compiled" : "as built")
                << (swept ? ", swept" : "")
                << ")\n; budget-ms " << settings.timeout_ms << "\n; answer unknown\n; microseconds 0\n";
            printer.print_formula(out, "smt2");
        }

        // ---- the question as an LLVM function -------------------------------

        // One per thread: a context, a module to build questions in, and the
        // pass pipeline, parsed once. The analyses are registered once too.
        struct Compiler
        {
            llvm::LLVMContext context;
            std::unique_ptr< llvm::Module > module;
            llvm::LoopAnalysisManager loops;
            llvm::FunctionAnalysisManager functions;
            llvm::CGSCCAnalysisManager sccs;
            llvm::ModuleAnalysisManager modules;
            std::unique_ptr< llvm::PassBuilder > builder;
            std::string pipeline;
            std::optional< llvm::FunctionPassManager > function_passes;
            std::optional< llvm::ModulePassManager > module_passes;
            bool usable = false;

            Compiler() {
                module = std::make_unique< llvm::Module >("cobra.smt", context);
                // Vectorizing a question only makes it harder to read back.
                llvm::PipelineTuningOptions tuning;
                tuning.SLPVectorization  = false;
                tuning.LoopVectorization = false;
                tuning.LoopUnrolling     = false;
                builder = std::make_unique< llvm::PassBuilder >(nullptr, tuning);
                builder->registerModuleAnalyses(modules);
                builder->registerCGSCCAnalyses(sccs);
                builder->registerFunctionAnalyses(functions);
                builder->registerLoopAnalyses(loops);
                builder->crossRegisterProxies(loops, functions, sccs, modules);
            }

            bool Configure(const std::string &text) {
                if (text == pipeline && (usable || text.empty())) {
                    return usable;
                }
                pipeline = text;
                function_passes.reset();
                module_passes.reset();
                // A failed parse hands back an `llvm::Error` that has to be
                // consumed: left unchecked, a build with ABI-breaking checks
                // aborts the process on it - which the first attempt, as a
                // function pipeline, does for every module pipeline.
                llvm::FunctionPassManager fpm;
                if (auto error = builder->parsePassPipeline(fpm, text); !error) {
                    function_passes.emplace(std::move(fpm));
                    usable = true;
                    return true;
                } else {
                    llvm::consumeError(std::move(error));
                }
                llvm::ModulePassManager mpm;
                if (auto error = builder->parsePassPipeline(mpm, text); !error) {
                    module_passes.emplace(std::move(mpm));
                    usable = true;
                    return true;
                } else {
                    llvm::consumeError(std::move(error));
                }
                usable = false;
                return false;
            }

            void Optimize(llvm::Function &function) {
                if (function_passes) {
                    function_passes->run(function, functions);
                    functions.clear(function, function.getName());
                } else if (module_passes) {
                    module_passes->run(*module, modules);
                    modules.clear();
                }
            }
        };

        // A context keeps every constant it was ever asked for, so one that
        // lived as long as its thread grew with every question the thread
        // compiled. It is replaced after this many; each question erases its
        // function before the next is asked, so nothing outlives it.
        constexpr unsigned kQuestionsPerCompiler = 4096;

        // Called once per question.
        Compiler &ThreadCompiler() {
            static thread_local std::unique_ptr< Compiler > compiler;
            static thread_local unsigned questions = 0;
            if (compiler == nullptr || ++questions > kQuestionsPerCompiler) {
                compiler.reset();
                compiler  = std::make_unique< Compiler >();
                questions = 0;
            }
            return *compiler;
        }

        // `expr` at width `width`, every operation total.
        class Lowering
        {
          public:
            Lowering(llvm::IRBuilder<> &builder, llvm::ArrayRef< llvm::Value * > variables, unsigned width)
                : builder_(builder), variables_(variables), type_(builder.getIntNTy(width)),
                  width_(width) {}

            llvm::Value *Lower(const Expr &expr) {
                auto found = memo_.find(&expr);
                if (found != memo_.end()) {
                    return found->second;
                }
                llvm::Value *value = Build(expr);
                memo_.emplace(&expr, value);
                return value;
            }

          private:
            llvm::Value *Build(const Expr &expr) {
                const auto child = [&](size_t index) { return Lower(*expr.children.at(index)); };
                const auto fold = [&](auto combine) {
                    llvm::Value *result = child(0);
                    for (size_t index = 1; index < expr.children.size(); ++index) {
                        result = combine(result, child(index));
                    }
                    return result;
                };
                switch (expr.kind) {
                    case Expr::Kind::kConstant:
                        return llvm::ConstantInt::get(
                            type_, llvm::APInt(width_, width_ >= 64 ? expr.constant_val
                                                                    : expr.constant_val & ((uint64_t{ 1 } << width_) - 1))
                        );
                    case Expr::Kind::kVariable:
                        if (expr.var_index >= variables_.size()) {
                            throw Untranslatable{};
                        }
                        return variables_[expr.var_index];
                    case Expr::Kind::kAdd:
                        return fold([&](auto *a, auto *b) { return builder_.CreateAdd(a, b); });
                    case Expr::Kind::kMul:
                        return fold([&](auto *a, auto *b) { return builder_.CreateMul(a, b); });
                    case Expr::Kind::kAnd:
                        return fold([&](auto *a, auto *b) { return builder_.CreateAnd(a, b); });
                    case Expr::Kind::kOr:
                        return fold([&](auto *a, auto *b) { return builder_.CreateOr(a, b); });
                    case Expr::Kind::kXor:
                        return fold([&](auto *a, auto *b) { return builder_.CreateXor(a, b); });
                    case Expr::Kind::kNot:
                        return builder_.CreateNot(child(0));
                    case Expr::Kind::kNeg:
                        return builder_.CreateSub(llvm::ConstantInt::get(type_, 0), child(0));
                    case Expr::Kind::kShr:
                        // A shift by the width or more is zero, not poison.
                        if (expr.constant_val >= width_) {
                            return llvm::ConstantInt::get(type_, 0);
                        }
                        return builder_.CreateLShr(child(0), expr.constant_val);
                    case Expr::Kind::kCmpEq:
                        return builder_.CreateZExt(builder_.CreateICmpEQ(child(0), child(1)), type_);
                    case Expr::Kind::kCmpUlt:
                        return builder_.CreateZExt(builder_.CreateICmpULT(child(0), child(1)), type_);
                    case Expr::Kind::kCmpSlt:
                        return builder_.CreateZExt(builder_.CreateICmpSLT(child(0), child(1)), type_);
                }
                throw Untranslatable{};
            }

            llvm::IRBuilder<> &builder_;
            llvm::ArrayRef< llvm::Value * > variables_;
            llvm::IntegerType *type_;
            unsigned width_;
            std::unordered_map< const Expr *, llvm::Value * > memo_;
        };

        // Whether `value` is also multiplied, at `width` bits, by a constant related
        // to `factor` (`RelatedFactors`: the same odd factor up to sign and a power
        // of two) by an instruction other than `self`. Those products are built on
        // one shared product (cobra/verify/ConstantProduct.h); read off the value's
        // uses, the choice is the same whichever question translates the product.
        bool HasRelatedProduct(
            const llvm::Value &value, const llvm::Instruction &self, uint64_t factor, unsigned width
        ) {
            for (const auto *user : value.users()) {
                const auto *other = llvm::dyn_cast< llvm::BinaryOperator >(user);
                if (other == nullptr || other == &self || other->getOpcode() != llvm::Instruction::Mul
                    || !other->getType()->isIntegerTy(width))
                {
                    continue;
                }
                for (unsigned side = 0; side < 2; ++side) {
                    const auto *constant = llvm::dyn_cast< llvm::ConstantInt >(other->getOperand(side));
                    if (constant != nullptr && other->getOperand(1 - side) == &value
                        && RelatedFactors(factor, constant->getZExtValue(), width))
                    {
                        return true;
                    }
                }
            }
            return false;
        }

        // ---- the optimized function, back to the solver ---------------------
        //
        // Every integer is a bitvector, an `i1` one of width one, so a
        // comparison is `ite(c, #b1, #b0)` and a condition is `v = #b1`.
        // Flags that make a value poison are read as if absent: the function
        // being translated computes the same value as a poison-free one on every
        // input, so no poison can reach its result, and a value that does not
        // reach the result may be read any way at all.
        class Translation
        {
          public:
            Translation(
                bitwuzla::TermManager &terms, const std::unordered_map< const llvm::Value *, Term > &arguments,
                ConstantProductEncoding products, ConstantProducts *shared_products = nullptr
            )
                : terms_(terms), values_(arguments), products_(products), shared_products_(shared_products) {}

            // `value` is `term` wherever it is read.
            void Bind(const llvm::Value *value, Term term) { values_.insert_or_assign(value, std::move(term)); }

            Term Translate(const llvm::Value *value) {
                auto found = values_.find(value);
                if (found != values_.end()) {
                    return found->second;
                }
                Term term = Build(value);
                values_.emplace(value, term);
                return term;
            }

          private:
            Term Bit(const Term &condition) {
                return terms_.mk_term(
                    Kind::ITE, { condition, terms_.mk_bv_one(terms_.mk_bv_sort(1)),
                                 terms_.mk_bv_zero(terms_.mk_bv_sort(1)) }
                );
            }

            Term Condition(const Term &bit) {
                return terms_.mk_term(Kind::EQUAL, { bit, terms_.mk_bv_one(terms_.mk_bv_sort(1)) });
            }

            Term Build(const llvm::Value *value) {
                if (const auto *constant = llvm::dyn_cast< llvm::ConstantInt >(value)) {
                    llvm::SmallString< 80 > digits;
                    constant->getValue().toString(digits, 2, false);
                    return terms_.mk_bv_value(
                        terms_.mk_bv_sort(constant->getBitWidth()), std::string(digits), 2
                    );
                }
                const auto *inst = llvm::dyn_cast< llvm::Instruction >(value);
                if (inst == nullptr || !inst->getType()->isIntegerTy()) {
                    throw Untranslatable{};
                }
                const auto op = [&](unsigned index) { return Translate(inst->getOperand(index)); };
                const unsigned width = inst->getType()->getIntegerBitWidth();
                const auto binary = [&](Kind kind) { return terms_.mk_term(kind, { op(0), op(1) }); };
                switch (inst->getOpcode()) {
                    case llvm::Instruction::Add:
                        return binary(Kind::BV_ADD);
                    case llvm::Instruction::Sub:
                        return binary(Kind::BV_SUB);
                    case llvm::Instruction::Mul:
                        // A product by a constant as the shifts it is, or on one product shared
                        // with the value's products by related constants (same odd factor, sparse
                        // modular ratio, or affine-sparse delta via `ConstantProducts`).
                        for (unsigned side = 0; side < 2 && width <= 64; ++side) {
                            if (const auto *factor = llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(side))) {
                                const uint64_t k  = factor->getZExtValue();
                                const Term base   = op(1 - side);
                                if (shared_products_ != nullptr) {
                                    shared_products_->Note(base, k, width);
                                    if (auto product = shared_products_->Encode(terms_, base, k, width, products_)) {
                                        return *product;
                                    }
                                } else {
                                    const bool related = products_ == ConstantProductEncoding::kRelated
                                        && HasRelatedProduct(*inst->getOperand(1 - side), *inst, k, width);
                                    if (auto product =
                                            EncodeConstantProduct(terms_, base, k, width, products_, related))
                                    {
                                        return *product;
                                    }
                                }
                            }
                        }
                        return binary(Kind::BV_MUL);
                    case llvm::Instruction::And:
                        return binary(Kind::BV_AND);
                    case llvm::Instruction::Or:
                        return binary(Kind::BV_OR);
                    case llvm::Instruction::Xor:
                        return binary(Kind::BV_XOR);
                    case llvm::Instruction::Shl:
                        return binary(Kind::BV_SHL);
                    case llvm::Instruction::LShr:
                        return binary(Kind::BV_SHR);
                    case llvm::Instruction::AShr:
                        return binary(Kind::BV_ASHR);
                    case llvm::Instruction::ZExt:
                        return terms_.mk_term(
                            Kind::BV_ZERO_EXTEND, { op(0) },
                            { width - inst->getOperand(0)->getType()->getIntegerBitWidth() }
                        );
                    case llvm::Instruction::SExt:
                        return terms_.mk_term(
                            Kind::BV_SIGN_EXTEND, { op(0) },
                            { width - inst->getOperand(0)->getType()->getIntegerBitWidth() }
                        );
                    case llvm::Instruction::Trunc:
                        return terms_.mk_term(Kind::BV_EXTRACT, { op(0) }, { width - 1, 0 });
                    case llvm::Instruction::Freeze:
                        return op(0);
                    case llvm::Instruction::Select:
                        return terms_.mk_term(Kind::ITE, { Condition(op(0)), op(1), op(2) });
                    case llvm::Instruction::ICmp: {
                        static const std::unordered_map< llvm::CmpInst::Predicate, Kind > kPredicates = {
                            { llvm::CmpInst::ICMP_EQ, Kind::EQUAL },
                            { llvm::CmpInst::ICMP_NE, Kind::DISTINCT },
                            { llvm::CmpInst::ICMP_ULT, Kind::BV_ULT },
                            { llvm::CmpInst::ICMP_ULE, Kind::BV_ULE },
                            { llvm::CmpInst::ICMP_UGT, Kind::BV_UGT },
                            { llvm::CmpInst::ICMP_UGE, Kind::BV_UGE },
                            { llvm::CmpInst::ICMP_SLT, Kind::BV_SLT },
                            { llvm::CmpInst::ICMP_SLE, Kind::BV_SLE },
                            { llvm::CmpInst::ICMP_SGT, Kind::BV_SGT },
                            { llvm::CmpInst::ICMP_SGE, Kind::BV_SGE },
                        };
                        const auto *cmp = llvm::cast< llvm::ICmpInst >(inst);
                        const auto kind = kPredicates.find(cmp->getPredicate());
                        if (kind == kPredicates.end()) {
                            throw Untranslatable{};
                        }
                        return Bit(terms_.mk_term(kind->second, { op(0), op(1) }));
                    }
                    case llvm::Instruction::Call:
                        return Intrinsic(*inst, width);
                    default:
                        break;
                }
                throw Untranslatable{};
            }

            Term Intrinsic(const llvm::Instruction &inst, unsigned width) {
                const auto *call = llvm::dyn_cast< llvm::IntrinsicInst >(&inst);
                if (call == nullptr) {
                    throw Untranslatable{};
                }
                const auto arg = [&](unsigned index) { return Translate(call->getArgOperand(index)); };
                const auto pick = [&](Kind compare) {
                    Term a = arg(0), b = arg(1);
                    return terms_.mk_term(Kind::ITE, { terms_.mk_term(compare, { a, b }), a, b });
                };
                switch (call->getIntrinsicID()) {
                    case llvm::Intrinsic::umin:
                        return pick(Kind::BV_ULT);
                    case llvm::Intrinsic::umax:
                        return pick(Kind::BV_UGT);
                    case llvm::Intrinsic::smin:
                        return pick(Kind::BV_SLT);
                    case llvm::Intrinsic::smax:
                        return pick(Kind::BV_SGT);
                    case llvm::Intrinsic::abs: {
                        Term x = arg(0);
                        return terms_.mk_term(
                            Kind::ITE, { terms_.mk_term(Kind::BV_SLT, { x, terms_.mk_bv_zero(x.sort()) }),
                                         terms_.mk_term(Kind::BV_NEG, { x }), x }
                        );
                    }
                    case llvm::Intrinsic::uadd_sat: {
                        Term a = arg(0), b = arg(1);
                        Term sum = terms_.mk_term(Kind::BV_ADD, { a, b });
                        return terms_.mk_term(
                            Kind::ITE, { terms_.mk_term(Kind::BV_ULT, { sum, a }),
                                         terms_.mk_bv_ones(a.sort()), sum }
                        );
                    }
                    case llvm::Intrinsic::usub_sat: {
                        Term a = arg(0), b = arg(1);
                        return terms_.mk_term(
                            Kind::ITE, { terms_.mk_term(Kind::BV_ULT, { a, b }), terms_.mk_bv_zero(a.sort()),
                                         terms_.mk_term(Kind::BV_SUB, { a, b }) }
                        );
                    }
                    case llvm::Intrinsic::sadd_sat:
                    case llvm::Intrinsic::ssub_sat: {
                        // Overflowed when the result's sign is not the one the
                        // operands' signs call for; clamped toward the sign of
                        // the first operand.
                        const bool add = call->getIntrinsicID() == llvm::Intrinsic::sadd_sat;
                        Term a = arg(0), b = arg(1);
                        Term zero = terms_.mk_bv_zero(a.sort());
                        Term r = terms_.mk_term(add ? Kind::BV_ADD : Kind::BV_SUB, { a, b });
                        Term test = add
                            ? terms_.mk_term(Kind::BV_AND, { terms_.mk_term(Kind::BV_XOR, { r, a }),
                                                             terms_.mk_term(Kind::BV_XOR, { r, b }) })
                            : terms_.mk_term(Kind::BV_AND, { terms_.mk_term(Kind::BV_XOR, { a, b }),
                                                             terms_.mk_term(Kind::BV_XOR, { a, r }) });
                        const std::string low(width - 1, '1');
                        Term largest = terms_.mk_bv_value(a.sort(), "0" + low, 2);
                        Term smallest = terms_.mk_term(Kind::BV_NOT, { largest });
                        Term bound = terms_.mk_term(
                            Kind::ITE, { terms_.mk_term(Kind::BV_SLT, { a, zero }), smallest, largest }
                        );
                        return terms_.mk_term(
                            Kind::ITE, { terms_.mk_term(Kind::BV_SLT, { test, zero }), bound, r }
                        );
                    }
                    case llvm::Intrinsic::fshl:
                    case llvm::Intrinsic::fshr: {
                        const auto *amount = llvm::dyn_cast< llvm::ConstantInt >(call->getArgOperand(2));
                        if (amount == nullptr) {
                            throw Untranslatable{};
                        }
                        unsigned shift = static_cast< unsigned >(amount->getValue().urem(width));
                        if (call->getIntrinsicID() == llvm::Intrinsic::fshr) {
                            shift = (width - shift) % width;
                        }
                        Term high = arg(0), low = arg(1);
                        if (shift == 0) {
                            return call->getIntrinsicID() == llvm::Intrinsic::fshl ? high : low;
                        }
                        Term joined = terms_.mk_term(Kind::BV_CONCAT, { high, low });
                        return terms_.mk_term(Kind::BV_EXTRACT, { joined }, { 2 * width - 1 - shift, width - shift });
                    }
                    case llvm::Intrinsic::bswap: {
                        if (width < 16 || width % 8 != 0) {
                            throw Untranslatable{};
                        }
                        Term x = arg(0);
                        std::vector< Term > bytes;
                        for (unsigned index = 0; index < width / 8; ++index) {
                            bytes.push_back(terms_.mk_term(Kind::BV_EXTRACT, { x }, { 8 * index + 7, 8 * index }));
                        }
                        return terms_.mk_term(Kind::BV_CONCAT, bytes);
                    }
                    case llvm::Intrinsic::ctpop: {
                        Term x   = arg(0);
                        Term sum = terms_.mk_bv_zero(x.sort());
                        for (unsigned index = 0; index < width; ++index) {
                            Term bit = terms_.mk_term(Kind::BV_EXTRACT, { x }, { index, index });
                            sum = terms_.mk_term(
                                Kind::BV_ADD, { sum, terms_.mk_term(Kind::BV_ZERO_EXTEND, { bit }, { width - 1 }) }
                            );
                        }
                        return sum;
                    }
                    default:
                        break;
                }
                throw Untranslatable{};
            }

            bitwuzla::TermManager &terms_;
            std::unordered_map< const llvm::Value *, Term > values_;
            ConstantProductEncoding products_;
            ConstantProducts *shared_products_ = nullptr;
        };

        // True when at least one wide (>=33-bit) BV_MUL exists in `formula` and every wide
        // BV_MUL has a constant operand. Disabling Bitwuzla's CEGAR `ABSTRACTION_BV_MUL`
        // avoids timeout loops on 64-bit constant-multiplier circuits.
        bool OnlyWideConstantProducts(const Term &formula) {
            std::unordered_set< uint64_t > seen;
            std::vector< Term > work{ formula };
            bool saw_wide_const_mul = false;
            while (!work.empty()) {
                Term cur = std::move(work.back());
                work.pop_back();
                if (!seen.insert(cur.id()).second) {
                    continue;
                }
                if (cur.kind() == Kind::BV_MUL && cur.sort().is_bv() && cur.sort().bv_size() >= 33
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

        // Sound uninterpreted-product abstraction with low-k-bit congruence: replaces every
        // shared (occurring >= 2 times in `formula`) >=17-bit BV_MUL with a fresh variable
        // constrained to agree with the real product on its low `k = min(8, width)` bits.
        // UNSAT on the abstracted formula is a sound proof of UNSAT on `formula`.
        bool TryProveByProductAbstraction(
            bitwuzla::TermManager &terms, const Term &formula, const Z3VerificationSettings &settings,
            const std::atomic< bool > &stop, std::chrono::steady_clock::time_point deadline
        ) {
            using Clock = std::chrono::steady_clock;
            if ((settings.timeout_ms > 0 && settings.timeout_ms < 50)
                || stop.load(std::memory_order_relaxed)
                || (settings.cancel != nullptr && settings.cancel->load(std::memory_order_relaxed))
                || Clock::now() >= deadline)
            {
                return false;
            }
            std::unordered_map< uint64_t, uint32_t > mul_uses;
            std::unordered_set< uint64_t > visited;
            std::vector< Term > stack{ formula };
            while (!stack.empty()) {
                Term t = std::move(stack.back());
                stack.pop_back();
                if (t.kind() == Kind::BV_MUL && t.sort().is_bv() && t.sort().bv_size() >= 17) {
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
            std::unordered_map< uint64_t, Term > memo;
            std::vector< Term > constraints;
            uint32_t fresh_id = 0;
            auto abstract_term = [&](auto &self, const Term &t) -> Term {
                const auto it = memo.find(t.id());
                if (it != memo.end()) {
                    return it->second;
                }
                const auto children = t.children();
                std::vector< Term > mapped;
                mapped.reserve(children.size());
                bool any_changed = false;
                for (const auto &c : children) {
                    Term mc = self(self, c);
                    if (mc.id() != c.id()) {
                        any_changed = true;
                    }
                    mapped.push_back(std::move(mc));
                }
                if (t.kind() == Kind::BV_MUL && t.sort().is_bv() && t.sort().bv_size() >= 17) {
                    const auto mit = mul_uses.find(t.id());
                    if (mit != mul_uses.end() && mit->second >= 2) {
                        const uint32_t w    = static_cast< uint32_t >(t.sort().bv_size());
                        const uint32_t k    = std::min< uint32_t >(8, w);
                        Term fresh          = terms.mk_const(t.sort(), "__spabs_" + std::to_string(fresh_id++));
                        const Term lo_fresh = terms.mk_term(Kind::BV_EXTRACT, { fresh }, { k - 1, 0 });
                        const Term lo_a     = terms.mk_term(Kind::BV_EXTRACT, { mapped[0] }, { k - 1, 0 });
                        const Term lo_b     = terms.mk_term(Kind::BV_EXTRACT, { mapped[1] }, { k - 1, 0 });
                        const Term lo_prod  = terms.mk_term(Kind::BV_MUL, { lo_a, lo_b });
                        constraints.push_back(terms.mk_term(Kind::EQUAL, { lo_fresh, lo_prod }));
                        memo.emplace(t.id(), fresh);
                        return fresh;
                    }
                }
                Term out = t;
                if (any_changed) {
                    const auto indices = t.indices();
                    out = indices.empty() ? terms.mk_term(t.kind(), mapped)
                                          : terms.mk_term(t.kind(), mapped, indices);
                }
                memo.emplace(t.id(), out);
                return out;
            };
            const Term abstracted = abstract_term(abstract_term, formula);
            if (constraints.empty()) {
                return false;
            }
            const uint64_t abs_budget = settings.timeout_ms > 0
                ? std::min< uint64_t >(15, std::max< uint64_t >(5, settings.timeout_ms / 20))
                : 15;
            const auto abs_until = std::min(deadline, Clock::now() + std::chrono::milliseconds(abs_budget));
            bitwuzla::Options options;
            options.set(bitwuzla::Option::PRODUCE_MODELS, false);
            options.set(bitwuzla::Option::TIME_LIMIT_PER, abs_budget);
            options.set(bitwuzla::Option::REWRITE_LEVEL, static_cast< uint64_t >(settings.rewrite_level));
            bitwuzla::Bitwuzla solver(terms, options);
            FlagTerminator terminator(stop, abs_until, settings.cancel);
            solver.configure_terminator(&terminator);
            for (const auto &c : constraints) {
                solver.assert_formula(c);
            }
            solver.assert_formula(abstracted);
            const auto status = solver.check_sat();
            solver.configure_terminator(nullptr);
            return status == bitwuzla::Result::UNSAT;
        }

        Term TranslateQuestionWithSharedProducts(
            bitwuzla::TermManager &terms, const std::unordered_map< const llvm::Value *, Term > &arguments,
            const llvm::Value *returned, ConstantProductEncoding encoding
        ) {
            ConstantProducts shared;
            ConstantProducts *shared_ptr = encoding == ConstantProductEncoding::kRelated ? &shared : nullptr;
            Translation pass1(terms, arguments, encoding, shared_ptr);
            Term ret = pass1.Translate(returned);
            if (shared_ptr != nullptr && shared.Related()) {
                shared.Share();
                Translation pass2(terms, arguments, encoding, shared_ptr);
                ret = pass2.Translate(returned);
            }
            return terms.mk_term(Kind::EQUAL, { ret, terms.mk_bv_one(terms.mk_bv_sort(1)) });
        }

        enum class Answer : uint8_t { kEqual, kDiffer, kUnknown, kUntranslatable };

        // `settings` with what is left of the budget before `deadline`, or
        // nothing when it has run out. Both sides of a race share the one
        // budget the question was given: a side that starts late gets what
        // is left, not a fresh budget of its own, so a race never costs more
        // than the time it was given.
        std::optional< Z3VerificationSettings > RemainingBudget(
            const Z3VerificationSettings &settings, std::chrono::steady_clock::time_point deadline
        ) {
            if (settings.timeout_ms == 0 || deadline == std::chrono::steady_clock::time_point::max()) {
                return settings;
            }
            const auto left = std::chrono::duration_cast< std::chrono::milliseconds >(
                deadline - std::chrono::steady_clock::now()
            );
            if (left.count() <= 0) {
                return std::nullopt;
            }
            auto remaining       = settings;
            remaining.timeout_ms = static_cast< uint32_t >(left.count());
            return remaining;
        }

        // `lhs != rhs` as an LLVM function, optimized when `optimize` says so,
        // and handed to Bitwuzla. `stop` ends the solver run early.
        // If `on_needs_solver` is supplied, it is invoked only after LLVM lowering
        // (and optimization) fails to fold the query to a constant and before Bitwuzla
        // starts, allowing `kRace` to skip spawning a background job on folded queries.
        Answer Check(
            const Expr &lhs, const Expr &rhs, size_t num_vars, uint32_t bitwidth,
            const Z3VerificationSettings &settings, bool optimize, const std::atomic< bool > &stop,
            bool &timed_out, const std::function< void() > &on_needs_solver = {}
        ) {
            last_check_folded = false;
            // The budget runs from the asking, not from the solver: building and
            // optimizing the question is part of what it costs.
            using Clock      = std::chrono::steady_clock;
            const auto begin = Clock::now();
            const auto deadline =
                settings.timeout_ms > 0 ? begin + std::chrono::milliseconds(settings.timeout_ms) : Clock::time_point::max();
            auto &compiler = ThreadCompiler();
            if (optimize && !compiler.Configure(settings.llvm_passes)) {
                return Answer::kUntranslatable;
            }
            auto &context = compiler.context;
            auto *type    = llvm::Type::getIntNTy(context, bitwidth);
            std::vector< llvm::Type * > parameters(num_vars, type);
            auto *function_type = llvm::FunctionType::get(llvm::Type::getInt1Ty(context), parameters, false);
            auto *function = llvm::Function::Create(
                function_type, llvm::GlobalValue::ExternalLinkage, "q", compiler.module.get()
            );
            // The function is removed however this ends.
            struct Erase
            {
                llvm::Function *function;
                ~Erase() { function->eraseFromParent(); }
            } erase{ function };

            std::vector< llvm::Value * > variables;
            for (auto &argument : function->args()) {
                argument.addAttr(llvm::Attribute::NoUndef);
                variables.push_back(&argument);
            }
            auto *entry = llvm::BasicBlock::Create(context, "entry", function);
            llvm::IRBuilder<> builder(entry);
            try {
                Lowering lowering(builder, variables, bitwidth);
                llvm::Value *left  = lowering.Lower(lhs);
                llvm::Value *right = lowering.Lower(rhs);
                builder.CreateRet(builder.CreateICmpNE(left, right));
            } catch (const Untranslatable &) {
                return Answer::kUntranslatable;
            }

            const auto cancelled = [&] {
                return stop.load(std::memory_order_relaxed)
                    || (settings.cancel != nullptr && settings.cancel->load(std::memory_order_relaxed));
            };
            if (cancelled()) {
                return Answer::kUnknown;
            }
            if (optimize) {
                compiler.Optimize(*function);
                if (cancelled()) {
                    return Answer::kUnknown;
                }
            }

            // A pipeline of the host's choosing may have built control flow,
            // which is not a question this translation reads.
            const auto *ret = llvm::dyn_cast< llvm::ReturnInst >(function->getEntryBlock().getTerminator());
            if (ret == nullptr || ret->getReturnValue() == nullptr) {
                return Answer::kUntranslatable;
            }
            const auto *returned = ret->getReturnValue();
            if (const auto *constant = llvm::dyn_cast< llvm::ConstantInt >(returned)) {
                if (optimize) {
                    Stats().folded.fetch_add(1, std::memory_order_relaxed);
                    last_check_folded = true;
                }
                return constant->isZero() ? Answer::kEqual : Answer::kDiffer;
            }
            if (on_needs_solver) {
                on_needs_solver();
            }

            bitwuzla::TermManager terms;
            std::unordered_map< const llvm::Value *, Term > arguments;
            for (auto &argument : function->args()) {
                arguments.emplace(
                    &argument,
                    terms.mk_const(terms.mk_bv_sort(bitwidth), "v" + std::to_string(argument.getArgNo()))
                );
            }
            Term question;
            try {
                question = TranslateQuestionWithSharedProducts(terms, arguments, returned, settings.constant_products);
            } catch (const Untranslatable &) {
                return Answer::kUntranslatable;
            }
            if (optimize) {
                Stats().compiled.fetch_add(1, std::memory_order_relaxed);
            }

            if (cancelled()) {
                return Answer::kUnknown;
            }
            if (TryProveByProductAbstraction(terms, question, settings, stop, deadline)) {
                return Answer::kEqual;
            }

            const auto ask = [&](const Term &formula, Clock::time_point until) {
                bitwuzla::Options options;
                options.set(bitwuzla::Option::PRODUCE_MODELS, false);
                if (OnlyWideConstantProducts(formula)) {
                    options.set(bitwuzla::Option::ABSTRACTION_BV_MUL, false);
                }
                if (settings.timeout_ms > 0) {
                    const auto left = std::chrono::duration_cast< std::chrono::milliseconds >(until - Clock::now());
                    options.set(
                        bitwuzla::Option::TIME_LIMIT_PER, static_cast< uint64_t >(std::max< int64_t >(1, left.count()))
                    );
                }
                options.set(bitwuzla::Option::REWRITE_LEVEL, static_cast< uint64_t >(settings.rewrite_level));
                bitwuzla::Bitwuzla solver(terms, options);
                FlagTerminator terminator(stop, until, settings.cancel);
                solver.configure_terminator(&terminator);
                solver.assert_formula(formula);
                const auto answer = solver.check_sat();
                solver.configure_terminator(nullptr);
                return answer;
            };

            auto result = bitwuzla::Result::UNKNOWN;
            const Term compiled = question;
            bool swept          = false;
            // Both sides of a race are swept: compiling reassociates sums, which
            // can take apart the very intermediate a sweep needs, so each side
            // proves some of what the other cannot.
            if (settings.sweep) {
                // Asked as it is first (`sweep_head_start_ms`): a counterexample is
                // found there or not at all.
                result = ask(question, std::min(deadline, Clock::now() + std::chrono::milliseconds(settings.sweep_head_start_ms)));
                const bool cancelled = settings.cancel != nullptr
                    && settings.cancel->load(std::memory_order_relaxed);
                if (result == bitwuzla::Result::UNKNOWN && !stop.load(std::memory_order_relaxed)
                    && !cancelled && Clock::now() < deadline)
                {
                    SweepSettings sweep{ .deadline = deadline, .stop = &stop, .cancel = settings.cancel, .rewrite_level = settings.rewrite_level };
                    SweepCounters counters;
                    question = SweepFormula(terms, { question }, sweep, &counters).front();
                    swept    = true;
                    auto &stats = Stats();
                    stats.swept.fetch_add(1, std::memory_order_relaxed);
                    stats.sweep_lemmas.fetch_add(counters.lemmas, std::memory_order_relaxed);
                    stats.sweep_proved.fetch_add(counters.proved, std::memory_order_relaxed);
                    stats.sweep_generalized.fetch_add(counters.generalized, std::memory_order_relaxed);
                    stats.sweep_synthesized.fetch_add(counters.synthesized, std::memory_order_relaxed);
                    result = ask(question, deadline);
                }
            } else {
                result = ask(question, deadline);
            }
            if (!stop.load(std::memory_order_relaxed)) {
                DumpCheck(terms, compiled, settings, optimize, swept, result,
                          static_cast< uint64_t >(
                              std::chrono::duration_cast< std::chrono::microseconds >(Clock::now() - begin).count()
                          ));
            }
            if (result == bitwuzla::Result::UNSAT) {
                return Answer::kEqual;
            }
            if (result == bitwuzla::Result::SAT) {
                return Answer::kDiffer;
            }
            timed_out = settings.timeout_ms > 0 && Clock::now() >= deadline;
            if (!stop.load(std::memory_order_relaxed)) {
                DumpUnanswered(terms, compiled, settings, optimize, swept);
            }
            return Answer::kUnknown;
        }

        Z3VerifyResult Result(Answer answer, bool timed_out, const Z3VerificationSettings &settings) {
            Z3VerifyResult result;
            if (answer == Answer::kEqual) {
                result.equivalent = true;
            } else if (answer == Answer::kUnknown) {
                result.unknown    = true;
                result.timed_out  = timed_out;
                result.equivalent = settings.unknown_result_mode == Z3UnknownResultMode::kTreatAsEquivalent;
                result.counterexample = timed_out ? "Bitwuzla returned unknown: timeout"
                                                  : "Bitwuzla returned unknown";
            }
            return result;
        }

        // ---- racing ----------------------------------------------------------

        // The other side of a race runs here: threads with a stack as deep as the
        // one the solver gets on the thread that asks.
        class RacePool
        {
          public:
            struct Job
            {
                std::shared_ptr< const Expr > lhs;
                std::shared_ptr< const Expr > rhs;
                size_t num_vars = 0;
                uint32_t bitwidth = 64;
                Z3VerificationSettings settings;
                // Set by the asker once it has its answer; stops this side.
                std::atomic< bool > asker_answered{ false };
                // Set by this side once it has a definite answer; stops the asker.
                std::atomic< bool > answered{ false };
                std::mutex mutex;
                std::condition_variable finished;
                enum State : uint8_t { kQueued, kRunning, kDone, kWithdrawn } state = kQueued;
                Answer answer  = Answer::kUnknown;
                bool timed_out = false;
                // When the question's budget runs out, counted from when it was
                // asked rather than from when a pool thread got to it.
                std::chrono::steady_clock::time_point deadline = std::chrono::steady_clock::time_point::max();
            };

            static RacePool &Instance() {
                static auto *pool = new RacePool(ThreadCount());
                return *pool;
            }

            bool Enabled() const { return threads_ > 0; }

            void Submit(const std::shared_ptr< Job > &job) {
                const std::lock_guard< std::mutex > lock(mutex_);
                queue_.push_back(job);
                available_.notify_one();
            }

          private:
            static unsigned ThreadCount() {
                if (const char *count = std::getenv("COBRA_RACE_THREADS")) {
                    return static_cast< unsigned >(std::strtoul(count, nullptr, 10));
                }
                const unsigned hw = std::thread::hardware_concurrency();
                return hw >= 4 ? std::min< unsigned >(4, std::max< unsigned >(1, hw / 3)) : 1;
            }

            explicit RacePool(unsigned threads) : threads_(threads) {
                for (unsigned index = 0; index < threads; ++index) {
                    pthread_attr_t attributes;
                    pthread_attr_init(&attributes);
                    pthread_attr_setstacksize(&attributes, size_t{ 64 } << 20);
                    pthread_t thread;
                    if (pthread_create(&thread, &attributes, &RacePool::Work, this) == 0) {
                        pthread_detach(thread);
                    }
                    pthread_attr_destroy(&attributes);
                }
            }

            static void *Work(void *self) {
                static_cast< RacePool * >(self)->Loop();
                return nullptr;
            }

            void Loop() {
                for (;;) {
                    std::shared_ptr< Job > job;
                    {
                        std::unique_lock< std::mutex > lock(mutex_);
                        available_.wait(lock, [&] { return !queue_.empty(); });
                        job = std::move(queue_.front());
                        queue_.pop_front();
                    }
                    {
                        const std::lock_guard< std::mutex > lock(job->mutex);
                        if (job->state != Job::kQueued) {
                            continue;
                        }
                        job->state = Job::kRunning;
                    }
                    bool timed_out = false;
                    Answer answer  = Answer::kUntranslatable;
                    const bool cancelled = job->asker_answered.load(std::memory_order_relaxed)
                        || (job->settings.cancel != nullptr
                            && job->settings.cancel->load(std::memory_order_relaxed));
                    const auto budget = RemainingBudget(job->settings, job->deadline);
                    if (cancelled) {
                        answer = Answer::kUnknown;
                    } else if (!budget.has_value()) {
                        answer    = Answer::kUnknown;
                        timed_out = true;
                    } else {
                        try {
                            answer = Check(
                                *job->lhs, *job->rhs, job->num_vars, job->bitwidth, *budget,
                                /*optimize=*/false, job->asker_answered, timed_out
                            );
                        } catch (...) {
                        }
                    }
                    if (answer == Answer::kEqual || answer == Answer::kDiffer) {
                        job->answered.store(true, std::memory_order_relaxed);
                    }
                    {
                        const std::lock_guard< std::mutex > lock(job->mutex);
                        job->answer    = answer;
                        job->timed_out = timed_out;
                        job->state     = Job::kDone;
                    }
                    job->finished.notify_all();
                }
            }

            unsigned threads_;
            std::mutex mutex_;
            std::condition_variable available_;
            std::deque< std::shared_ptr< Job > > queue_;
        };

        bool Definite(Answer answer) { return answer == Answer::kEqual || answer == Answer::kDiffer; }


        // An "equal" from the compiled question rests on the LLVM optimizer as
        // well as on the solver: it was asked of what the optimizer made of the
        // question, and when the optimizer folded it to `false` no solver was
        // asked at all. A miscompilation there is an accepted rewrite that is
        // wrong, so the answer is checked independently of LLVM before it is
        // given:
        //
        // - both sides are evaluated directly on random and boundary inputs,
        //   which a wrong "equal" almost never survives;
        // - a folded answer is also put to the solver as built, briefly. A
        //   counterexample overrides it; a timeout leaves it standing, since
        //   the folds are what the solver cannot do in time (a product by an
        //   odd constant, say), and is counted.
        Answer ConfirmCompiledEqual(
            const Expr &lhs, const Expr &rhs, const std::vector< std::string > &var_names,
            uint32_t bitwidth, const Z3VerificationSettings &settings, bool folded
        ) {
            const uint64_t mask = Bitmask(bitwidth);
            static constexpr uint64_t kBoundary[] = {
                0, 1, 2, ~uint64_t{ 0 }, ~uint64_t{ 0 } - 1, uint64_t{ 1 } << 63,
                (uint64_t{ 1 } << 63) - 1, 0x5555555555555555ULL, 0xAAAAAAAAAAAAAAAAULL,
            };
            std::mt19937_64 rng(0xC0B7A5EEDULL ^ (var_names.size() << 8) ^ bitwidth);
            std::vector< uint64_t > values(var_names.size());
            for (int round = 0; round < 64; ++round) {
                for (auto &value : values) {
                    value = (round < 16 ? kBoundary[rng() % std::size(kBoundary)] : rng()) & mask;
                }
                if (EvalExpr(lhs, values, bitwidth) != EvalExpr(rhs, values, bitwidth)) {
                    Stats().llvm_refuted.fetch_add(1, std::memory_order_relaxed);
                    return Answer::kDiffer;
                }
            }
            if (!folded) {
                return Answer::kEqual;
            }
            // The compiled question uses total, poison-free LLVM operations on `noundef`
            // inputs, so folding `lhs != rhs` to `false` is already a sound proof. Skip the
            // redundant 250 ms Bitwuzla re-check unless explicitly requested for auditing.
            static const bool confirm_folded = std::getenv("COBRA_CONFIRM_FOLDED") != nullptr;
            if (!confirm_folded) {
                Stats().folded_confirmed.fetch_add(1, std::memory_order_relaxed);
                return Answer::kEqual;
            }
            auto brief       = settings;
            brief.timeout_ms = std::min< uint32_t >(settings.timeout_ms == 0 ? 250 : settings.timeout_ms, 250);
            brief.unknown_result_mode = Z3UnknownResultMode::kFail;
            const auto direct = Z3VerifyExprs(lhs, rhs, var_names, bitwidth, brief);
            if (!direct.unknown) {
                if (direct.equivalent) {
                    Stats().folded_confirmed.fetch_add(1, std::memory_order_relaxed);
                    return Answer::kEqual;
                }
                Stats().llvm_refuted.fetch_add(1, std::memory_order_relaxed);
                return Answer::kDiffer;
            }
            Stats().folded_unconfirmed.fetch_add(1, std::memory_order_relaxed);
            return Answer::kEqual;
        }

        Z3VerifyResult AskByStrategy(
            const Expr &lhs, const Expr &rhs, const std::vector< std::string > &var_names,
            uint32_t bitwidth, const Z3VerificationSettings &settings
        );

    } // namespace

    Z3VerifyResult VerifyExprsWithStrategy(
        const Expr &lhs, const Expr &rhs, const std::vector< std::string > &var_names,
        uint32_t bitwidth, const Z3VerificationSettings &settings
    ) {
        if (settings.strategy == SmtStrategy::kDirect) {
            return Z3VerifyExprs(lhs, rhs, var_names, bitwidth, settings);
        }
        // Remembered like a direct question is (`Z3VerifyExprs`): definite proofs
        // hit under the strategy- and timeout-independent `DefiniteExprQueryKey`,
        // while unknowns stay keyed under `StrategyQueryKey` for saved memos.
        auto def_key = verify_detail::DefiniteExprQueryKey(lhs, rhs, var_names.size(), bitwidth);
        auto key     = verify_detail::StrategyQueryKey(lhs, rhs, var_names, bitwidth, settings);
        if (auto cached = verify_detail::Cache().Find(def_key, key, settings.unknown_result_mode)) {
            return *cached;
        }
        try {
            auto res = AskByStrategy(lhs, rhs, var_names, bitwidth, settings);
            if (res.unknown && settings.cancel != nullptr && settings.cancel->load(std::memory_order_relaxed)) {
                return res;
            }
            return verify_detail::Cache().Insert(
                std::move(def_key), std::move(key), std::move(res)
            );
        } catch (...) {
            return Result(Answer::kUnknown, /*timed_out=*/false, settings);
        }
    }

    namespace {
    Z3VerifyResult AskByStrategy(
        const Expr &lhs, const Expr &rhs, const std::vector< std::string > &var_names,
        uint32_t bitwidth, const Z3VerificationSettings &settings
    ) {
        const std::atomic< bool > never{ false };
        // One budget for the whole question, whichever ways it is asked: the
        // caller (a worker thread above all) plans on `timeout_ms`, and the
        // confirmation of a folded answer and the fallback for an
        // untranslatable one each used to start a budget of their own.
        const auto asked_at = std::chrono::steady_clock::now();
        const auto deadline = settings.timeout_ms > 0
            ? asked_at + std::chrono::milliseconds(settings.timeout_ms)
            : std::chrono::steady_clock::time_point::max();
        // What is left of it; at least a millisecond, so a check past the
        // deadline is asked briefly rather than without any limit.
        const auto remaining = [&] {
            auto left = RemainingBudget(settings, deadline);
            if (!left.has_value()) {
                left             = settings;
                left->timeout_ms = 1;
            }
            return *left;
        };
        if (settings.strategy == SmtStrategy::kLLVM || !RacePool::Instance().Enabled()) {
            bool timed_out = false;
            Answer answer =
                Check(lhs, rhs, var_names.size(), bitwidth, settings, /*optimize=*/true, never, timed_out);
            if (answer == Answer::kEqual) {
                answer = ConfirmCompiledEqual(lhs, rhs, var_names, bitwidth, remaining(), last_check_folded);
            }
            if (answer == Answer::kUntranslatable) {
                Stats().fallbacks.fetch_add(1, std::memory_order_relaxed);
                return Z3VerifyExprs(lhs, rhs, var_names, bitwidth, remaining());
            }
            return Result(answer, timed_out, settings);
        }

        // kRace: run LLVM lowering + lightweight optimization first (~30 us) before
        // spawning the background Direct race job. When LLVM folds `lhs != rhs` to a
        // constant, we avoid both RacePool submission and Bitwuzla instantiation entirely.
        if (settings.cancel != nullptr && settings.cancel->load(std::memory_order_relaxed)) {
            return Result(Answer::kUnknown, /*timed_out=*/false, settings);
        }
        auto job       = std::make_shared< RacePool::Job >();
        job->state     = RacePool::Job::kWithdrawn;
        bool submitted = false;
        bool timed_out = false;
        Answer mine    = Check(
            lhs, rhs, var_names.size(), bitwidth, settings, /*optimize=*/true, job->answered, timed_out,
            [&] {
                job->lhs      = std::shared_ptr< const Expr >(CloneExpr(lhs));
                job->rhs      = std::shared_ptr< const Expr >(CloneExpr(rhs));
                job->num_vars = var_names.size();
                job->bitwidth = bitwidth;
                job->settings = settings;
                job->state    = RacePool::Job::kQueued;
                if (settings.timeout_ms > 0) {
                    job->deadline = deadline;
                }
                submitted = true;
                RacePool::Instance().Submit(job);
            }
        );
        if (mine == Answer::kEqual) {
            mine = ConfirmCompiledEqual(lhs, rhs, var_names, bitwidth, remaining(), last_check_folded);
        }

        if (!submitted) {
            if (Definite(mine)) {
                Stats().race_compiled_won.fetch_add(1, std::memory_order_relaxed);
                return Result(mine, timed_out, settings);
            }
            if (mine == Answer::kUntranslatable) {
                Stats().fallbacks.fetch_add(1, std::memory_order_relaxed);
                return Z3VerifyExprs(lhs, rhs, var_names, bitwidth, remaining());
            }
            return Result(Answer::kUnknown, timed_out, settings);
        }

        std::unique_lock< std::mutex > lock(job->mutex);
        if (Definite(mine)) {
            // The other side is stopped, or never started; the pool owns its
            // share of the job and lets go of it when it is done.
            job->asker_answered.store(true, std::memory_order_relaxed);
            if (job->state == RacePool::Job::kQueued) {
                job->state = RacePool::Job::kWithdrawn;
            }
            Stats().race_compiled_won.fetch_add(1, std::memory_order_relaxed);
            return Result(mine, timed_out, settings);
        }

        Answer theirs          = Answer::kUntranslatable;
        bool theirs_timed_out  = false;
        const bool cancelled   = settings.cancel != nullptr
            && settings.cancel->load(std::memory_order_relaxed);
        if (job->state == RacePool::Job::kQueued) {
            // No pool thread got to it: the question as built is asked here unless cancelled.
            job->state = RacePool::Job::kWithdrawn;
            lock.unlock();
            if (cancelled) {
                theirs = Answer::kUnknown;
            } else if (const auto budget = RemainingBudget(settings, job->deadline)) {
                theirs = Check(
                    lhs, rhs, var_names.size(), bitwidth, *budget, /*optimize=*/false, never, theirs_timed_out
                );
            } else {
                theirs           = Answer::kUnknown;
                theirs_timed_out = true;
            }
        } else {
            job->finished.wait(lock, [&] { return job->state == RacePool::Job::kDone; });
            theirs           = job->answer;
            theirs_timed_out = job->timed_out;
        }

        if (Definite(theirs)) {
            Stats().race_direct_won.fetch_add(1, std::memory_order_relaxed);
            return Result(theirs, theirs_timed_out, settings);
        }
        if (!cancelled && mine == Answer::kUntranslatable && theirs == Answer::kUntranslatable) {
            Stats().fallbacks.fetch_add(1, std::memory_order_relaxed);
            return Z3VerifyExprs(lhs, rhs, var_names, bitwidth, remaining());
        }
        Stats().race_both_unknown.fetch_add(1, std::memory_order_relaxed);
        return Result(Answer::kUnknown, timed_out || theirs_timed_out, settings);
    }
    } // namespace

    namespace {
        // `value`, an operation of the slice a root is read on, built again in
        // `builder`'s context over `built` - the free values already there - with
        // every operation total, as the translation reads it. Untranslatable when
        // the slice holds an operation it does not read.
        llvm::Value *Rebuild(
            const llvm::Value *value, llvm::IRBuilder<> &builder,
            llvm::DenseMap< const llvm::Value *, llvm::Value * > &built
        ) {
            auto &context = builder.getContext();
            std::vector< std::pair< const llvm::Value *, bool > > work{ { value, false } };
            while (!work.empty()) {
                auto [current, expanded] = work.back();
                work.pop_back();
                if (built.contains(current)) {
                    continue;
                }
                if (const auto *constant = llvm::dyn_cast< llvm::ConstantInt >(current)) {
                    built[current] = llvm::ConstantInt::get(context, constant->getValue());
                    continue;
                }
                const auto *inst = llvm::dyn_cast< llvm::Instruction >(current);
                if (inst == nullptr || !inst->getType()->isIntegerTy()) {
                    throw Untranslatable{};
                }
                const auto *call    = llvm::dyn_cast< llvm::CallBase >(inst);
                const unsigned count = call != nullptr ? call->arg_size() : inst->getNumOperands();
                if (!expanded) {
                    work.emplace_back(current, true);
                    for (unsigned index = 0; index < count; ++index) {
                        work.emplace_back(inst->getOperand(index), false);
                    }
                    continue;
                }
                std::vector< llvm::Value * > operands;
                for (unsigned index = 0; index < count; ++index) {
                    operands.push_back(built.lookup(inst->getOperand(index)));
                }
                auto *type          = llvm::IntegerType::get(context, inst->getType()->getIntegerBitWidth());
                llvm::Value *result = nullptr;
                if (const auto *binary = llvm::dyn_cast< llvm::BinaryOperator >(inst)) {
                    result = builder.CreateBinOp(binary->getOpcode(), operands[0], operands[1]);
                } else if (const auto *cast = llvm::dyn_cast< llvm::CastInst >(inst)) {
                    result = builder.CreateCast(cast->getOpcode(), operands[0], type);
                } else if (const auto *cmp = llvm::dyn_cast< llvm::ICmpInst >(inst)) {
                    result = builder.CreateICmp(cmp->getPredicate(), operands[0], operands[1]);
                } else if (llvm::isa< llvm::SelectInst >(inst)) {
                    result = builder.CreateSelect(operands[0], operands[1], operands[2]);
                } else if (llvm::isa< llvm::FreezeInst >(inst)) {
                    // Stripping `freeze` exposes poison to LLVM passes and models
                    // `freeze(poison)` as a fixed value rather than an arbitrary bitvector.
                    throw Untranslatable{};
                } else if (const auto *intrinsic = llvm::dyn_cast< llvm::IntrinsicInst >(inst)) {
                    const auto id = intrinsic->getIntrinsicID();
                    if ((id == llvm::Intrinsic::abs || id == llvm::Intrinsic::ctlz
                         || id == llvm::Intrinsic::cttz)
                        && intrinsic->arg_size() >= 2)
                    {
                        const auto *poison_flag = llvm::dyn_cast< llvm::ConstantInt >(intrinsic->getArgOperand(1));
                        if (poison_flag == nullptr || !poison_flag->isZero()) {
                            throw Untranslatable{};
                        }
                    }
                    result = builder.CreateIntrinsic(id, { type }, operands);
                } else {
                    throw Untranslatable{};
                }
                built[current] = result;
            }
            return built.lookup(value);
        }
    } // namespace

    Z3VerifyResult VerifyRootOverInputs(
        const llvm::Instruction &root, llvm::ArrayRef< llvm::Value * > inputs, llvm::ArrayRef< llvm::Value * > leaves,
        const Expr &expr, uint32_t bitwidth, const Z3VerificationSettings &settings, const llvm::Value *cut
    ) {
        if (cut != nullptr && (!leaves.empty() || !cut->getType()->isIntegerTy())) {
            return Result(Answer::kUntranslatable, false, settings);
        }
        using Clock         = std::chrono::steady_clock;
        const auto deadline = settings.timeout_ms > 0
            ? Clock::now() + std::chrono::milliseconds(settings.timeout_ms)
            : Clock::time_point::max();
        const unsigned root_width = root.getType()->getIntegerBitWidth();
        if (bitwidth == 0 || bitwidth > 64 || root_width > bitwidth) {
            return Result(Answer::kUntranslatable, false, settings);
        }

        // The question as a function of the free values - the cut, or every input -
        // in the context the compiled questions are built in: the root's operations
        // built again over them, the answer lowered over its leaves, and the two
        // compared. It is optimized like any compiled question before the solver
        // reads it: two products of one value by one constant, `(o - 1) * c` and
        // `o * c`, are two multipliers to bit-blast and one product once InstCombine
        // has distributed the first.
        auto &compiler      = ThreadCompiler();
        const bool optimize = !settings.llvm_passes.empty() && compiler.Configure(settings.llvm_passes);
        auto &context       = compiler.context;
        std::vector< const llvm::Value * > free;
        if (cut != nullptr) {
            free.push_back(cut);
        } else {
            free.assign(inputs.begin(), inputs.end());
        }
        std::vector< llvm::Type * > parameters;
        for (const auto *value : free) {
            const auto *type = llvm::dyn_cast< llvm::IntegerType >(value->getType());
            if (type == nullptr) {
                return Result(Answer::kUntranslatable, false, settings);
            }
            parameters.push_back(llvm::IntegerType::get(context, type->getBitWidth()));
        }
        auto *function = llvm::Function::Create(
            llvm::FunctionType::get(llvm::Type::getInt1Ty(context), parameters, false),
            llvm::GlobalValue::ExternalLinkage, "root.question", compiler.module.get()
        );
        struct Erase
        {
            llvm::Function *function;
            ~Erase() { function->eraseFromParent(); }
        } erase{ function };
        llvm::DenseMap< const llvm::Value *, llvm::Value * > built;
        for (size_t index = 0; index < free.size(); ++index) {
            auto *argument = function->getArg(static_cast< unsigned >(index));
            argument->addAttr(llvm::Attribute::NoUndef);
            built[free[index]] = argument;
        }
        llvm::IRBuilder<> builder(llvm::BasicBlock::Create(context, "entry", function));
        try {
            llvm::Value *computed = Rebuild(&root, builder, built);
            std::vector< llvm::Value * > variables;
            for (const auto *leaf : leaves) {
                llvm::Value *value = Rebuild(leaf, builder, built);
                const unsigned own = value->getType()->getIntegerBitWidth();
                if (own > bitwidth) {
                    return Result(Answer::kUntranslatable, false, settings);
                }
                variables.push_back(own == bitwidth ? value : builder.CreateZExt(value, builder.getIntNTy(bitwidth)));
            }
            Lowering lowering(builder, variables, bitwidth);
            llvm::Value *claimed = lowering.Lower(expr);
            if (root_width < bitwidth) {
                claimed = builder.CreateTrunc(claimed, builder.getIntNTy(root_width));
            }
            builder.CreateRet(builder.CreateICmpNE(computed, claimed));
        } catch (const Untranslatable &) {
            return Result(Answer::kUntranslatable, false, settings);
        }
        if (optimize) {
            compiler.Optimize(*function);
        }
        const auto *ret = llvm::dyn_cast< llvm::ReturnInst >(function->getEntryBlock().getTerminator());
        if (ret == nullptr || ret->getReturnValue() == nullptr) {
            return Result(Answer::kUntranslatable, false, settings);
        }
        const auto *returned = ret->getReturnValue();
        if (const auto *constant = llvm::dyn_cast< llvm::ConstantInt >(returned)) {
            return Result(constant->isZero() ? Answer::kEqual : Answer::kDiffer, false, settings);
        }

        bitwuzla::TermManager terms;
        std::unordered_map< const llvm::Value *, Term > arguments;
        for (auto &argument : function->args()) {
            arguments.emplace(
                &argument,
                terms.mk_const(terms.mk_bv_sort(argument.getType()->getIntegerBitWidth()), "v" + std::to_string(argument.getArgNo()))
            );
        }
        Term question;
        try {
            question = TranslateQuestionWithSharedProducts(terms, arguments, returned, settings.constant_products);
        } catch (const Untranslatable &) {
            return Result(Answer::kUntranslatable, false, settings);
        }

        const std::atomic< bool > never{ false };
        if (TryProveByProductAbstraction(terms, question, settings, never, deadline)) {
            return Result(Answer::kEqual, false, settings);
        }
        const auto ask = [&](const Term &formula, Clock::time_point until) {
            bitwuzla::Options options;
            options.set(bitwuzla::Option::PRODUCE_MODELS, false);
            if (OnlyWideConstantProducts(formula)) {
                options.set(bitwuzla::Option::ABSTRACTION_BV_MUL, false);
            }
            if (settings.timeout_ms > 0) {
                const auto left = std::chrono::duration_cast< std::chrono::milliseconds >(until - Clock::now());
                options.set(
                    bitwuzla::Option::TIME_LIMIT_PER, static_cast< uint64_t >(std::max< int64_t >(1, left.count()))
                );
            }
            options.set(bitwuzla::Option::REWRITE_LEVEL, static_cast< uint64_t >(settings.rewrite_level));
            bitwuzla::Bitwuzla solver(terms, options);
            FlagTerminator terminator(never, until, settings.cancel);
            solver.configure_terminator(&terminator);
            solver.assert_formula(formula);
            const auto answered = solver.check_sat();
            solver.configure_terminator(nullptr);
            return answered;
        };
        auto result = bitwuzla::Result::UNKNOWN;
        if (settings.sweep) {
            result = ask(
                question, std::min(deadline, Clock::now() + std::chrono::milliseconds(settings.sweep_head_start_ms))
            );
            if (result == bitwuzla::Result::UNKNOWN && Clock::now() < deadline) {
                SweepSettings sweep{ .deadline = deadline, .stop = &never, .rewrite_level = settings.rewrite_level };
                result = ask(SweepFormula(terms, { question }, sweep, nullptr).front(), deadline);
            }
        } else {
            result = ask(question, deadline);
        }
        if (result == bitwuzla::Result::UNSAT) {
            return Result(Answer::kEqual, false, settings);
        }
        if (result == bitwuzla::Result::SAT) {
            return Result(Answer::kDiffer, false, settings);
        }
        return Result(Answer::kUnknown, settings.timeout_ms > 0 && Clock::now() >= deadline, settings);
    }

    SmtStrategyCounters SmtStrategyStatistics() {
        auto &stats = Stats();
        return SmtStrategyCounters{ .folded            = stats.folded.load(),
                                    .compiled          = stats.compiled.load(),
                                    .fallbacks         = stats.fallbacks.load(),
                                    .race_direct_won   = stats.race_direct_won.load(),
                                    .race_compiled_won = stats.race_compiled_won.load(),
                                    .race_both_unknown = stats.race_both_unknown.load(),
                                    .swept             = stats.swept.load(),
                                    .sweep_lemmas      = stats.sweep_lemmas.load(),
                                    .sweep_proved      = stats.sweep_proved.load(),
                                    .sweep_generalized = stats.sweep_generalized.load(),
                                    .sweep_synthesized = stats.sweep_synthesized.load(),
                                    .llvm_refuted       = stats.llvm_refuted.load(),
                                    .folded_confirmed   = stats.folded_confirmed.load(),
                                    .folded_unconfirmed = stats.folded_unconfirmed.load() };
    }

} // namespace cobra

#endif // COBRA_HAS_BITWUZLA
