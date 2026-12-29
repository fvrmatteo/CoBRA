#include "cobra/llvm/CobraPass.h"
#include "IRReconstructor.h"
#include "LocalDemandedBits.h"
#include "SmtStrategy.h"
#include "DeferredFingerprints.h"
#include "MBADetector.h"
#include "cobra/llvm/CobraStats.h"
#include "../verify/VerifyCache.h"
#include "cobra/verify/ProductFactor.h"
#include "cobra/core/BitWidth.h"
#include "cobra/core/CompiledExpr.h"
#include "cobra/core/ExprCost.h"
#include "cobra/core/ExprTraversal.h"
#include "cobra/core/RingProof.h"
#include "cobra/core/ShiftLifting.h"
#include "cobra/core/SubtermReading.h"
#include "cobra/core/AffineReading.h"
#include "cobra/core/ExprUtils.h"
#include "cobra/core/SignatureChecker.h"
#include "cobra/core/SignatureEval.h"
#include "cobra/core/Simplifier.h"

#ifdef COBRA_HAS_Z3
    #include "cobra/verify/Z3Verifier.h"
#endif

#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/Sequence.h"
#include "llvm/ADT/SetVector.h"
#include "llvm/ADT/SmallVector.h"
#include <numeric>
#include "llvm/ADT/Statistic.h"
#include "llvm/ADT/ScopeExit.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/StringSet.h"
#include "llvm/Analysis/AssumptionCache.h"
#include "llvm/Analysis/DemandedBits.h"
#include "llvm/Analysis/InstructionSimplify.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/Analysis.h"
#include "llvm/IR/Dominators.h"
#include "llvm/Transforms/Utils/Local.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/PassManager.h"
#include "llvm/IR/PatternMatch.h"
#include "llvm/Support/Debug.h"

#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/MapVector.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/Module.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/Format.h"
#include "llvm/Support/raw_ostream.h"

#include <algorithm>
#include <atomic>
#include <functional>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <map>
#include <memory>
#include <ctime>
#include <mutex>
#include <optional>
#include <random>
#include <shared_mutex>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <condition_variable>
#include <deque>
#include <thread>
#include <pthread.h>
#include <utility>
#include <vector>

#define DEBUG_TYPE "cobra"

STATISTIC(NumCandidates, "Number of MBA candidates found");
STATISTIC(NumSimplified, "Number of MBA expressions simplified");
STATISTIC(NumSkippedCost, "Number of candidates skipped (cost gate)");
STATISTIC(NumSkippedUnsupported, "Number of candidates skipped (unsupported)");
STATISTIC(NumOutcomeCacheHits, "Number of candidates served from the outcome cache");

namespace cobra {

    namespace {

        struct AtomicMinFloor
        {
            std::atomic< uint32_t > value{ UINT32_MAX };
            AtomicMinFloor() = default;
            AtomicMinFloor(const AtomicMinFloor &other)
                : value(other.value.load(std::memory_order_relaxed)) {}
            AtomicMinFloor(AtomicMinFloor &&other) noexcept
                : value(other.value.load(std::memory_order_relaxed)) {}
        };

        // What solving a candidate produced: either a replacement expression
        // that cleared the cost gate, or nothing.
        struct CandidateOutcome
        {
            std::unique_ptr< Expr > expr;
            std::vector< std::string > real_vars;
            // Where each of `real_vars` sits among the variables of the candidate
            // that was solved. The outcome is shared by every candidate with the
            // same key, and the key describes variables by position only, so a
            // position is the one thing about them that holds for all of those
            // candidates. Their names do not: the same name can stand at another
            // position in another tree - obfuscated code reads the same register
            // and frame slots in different roles - and binding a rewrite by name
            // there hands it the wrong leaves, with nothing on a cache hit to
            // catch it.
            std::vector< uint32_t > real_var_positions;
            // The solver could not decide this rewrite and the host's mode took
            // that for equivalence. Carried on the outcome because the outcome
            // is what the cache hands back: every rewrite it serves later stands
            // on the same unknown answer, and is counted as such.
            bool accepted_unknown = false;
            // Whether the rewrite has been through verification and passed it.
            // A rewrite is verified only once a candidate has shown it fits the
            // instruction budget: that check needs the rewrite built into the IR,
            // the proof does not need the IR at all, and the two are
            // independent - so a rewrite the budget turns down never has to be
            // proved, and one that fits is proved exactly as before. Until then
            // the cache holds it unverified, and the next candidate with the
            // same key that fits the budget pays for the proof.
            bool verified = false;
            // Found by reading the tree's conditions as variables
            // (`CobraPassOptions::boolean_variables`). Such a rewrite stands on
            // the merges of conditions the solver proved, and it is accepted
            // only on the solver's own proof that it equals the tree - see
            // `VerifyCandidate`.
            bool boolean_reading = false;
            // Proposed by the probes of the affine reading
            // (`CobraPassOptions::affine_reading`) and not by a search: a proof
            // that turns it down hands the tree to the other readings
            // (`VerifyCandidateOrOrdinary`).
            bool affine_reading = false;
            // Observed minimum IR operator counts for standard full-width
            // reconstructions of `expr`:
            // - `observed_min_ops`: `emitted + reused - leaf_casts` (total tree ops)
            // - `observed_min_added_ops`: `emitted - leaf_casts` (added ops lower bound)
            // Used to skip doomed over-budget IR rebuilds under ALL cost models.
            mutable AtomicMinFloor observed_min_ops{};
            mutable AtomicMinFloor observed_min_added_ops{};
        };

        // Which bits of a value its readers look at, as LLVM's demanded-bits
        // analysis says. A rewrite only has to agree with the tree on those, and
        // for a shift over a sum that is the difference between a semilinear
        // reading and none. The answer goes stale the moment a rewrite lands -
        // the new tree reads its leaves through different operators than the
        // old one did - so everything known is dropped after every one.
        //
        // The whole-function analysis is what it used to be rebuilt from, and
        // that rebuild was more than a quarter of the pass: a walk over every
        // instruction per rewrite. The question is almost always about a value
        // with a few readers, so it is answered over those readers instead
        // (`LocalDemandedBits`), and the whole-function analysis is kept for a
        // value whose readers reach much of the function.
        //
        // `CobraPassOptions::check_demanded_bits` answers every question both
        // ways and reports the ones where they disagree.
        class DemandedBitsOracle
        {
          public:
            // The function's assumptions and dominator tree, from the host's
            // analysis manager: the pass never changes the control flow, so
            // they hold for the whole run, and a host that already has them
            // need not build them again. Registered first, which does nothing
            // where the host has registered them already.
            DemandedBitsOracle(
                llvm::Function &f, CobraStatistics &stats, llvm::FunctionAnalysisManager &am,
                bool check
            )
                : f_(f), stats_(stats), check_(check),
                  assumptions_(Analysis< llvm::AssumptionAnalysis >(f, am)),
                  dominators_(Analysis< llvm::DominatorTreeAnalysis >(f, am)),
                  local_(assumptions_, dominators_, kMaxLocalRegion),
                  function_size_(f.getInstructionCount()) {}

            template< typename AnalysisT >
            static typename AnalysisT::Result &
            Analysis(llvm::Function &f, llvm::FunctionAnalysisManager &am) {
                am.registerPass([] { return AnalysisT(); });
                return am.getResult< AnalysisT >(f);
            }

            uint64_t MaskOf(llvm::Instruction *inst) {
                if (inst == nullptr || !inst->getType()->isIntegerTy()
                    || inst->getType()->getIntegerBitWidth() > 64)
                {
                    return UINT64_MAX;
                }
                const auto begin    = std::chrono::steady_clock::now();
                const auto before   = Counters();
                const uint64_t mask = Through(inst, 0);
                const auto after    = Counters();
                stats_.demanded_local_settled += after[0] - before[0];
                stats_.demanded_local_regions += after[1] - before[1];
                stats_.demanded_local_nodes += after[2] - before[2];
                stats_.demanded_local_declined += after[3] - before[3];
                stats_.demanded_nanoseconds += static_cast< uint64_t >(
                    std::chrono::duration_cast< std::chrono::nanoseconds >(
                        std::chrono::steady_clock::now() - begin
                    )
                        .count()
                );
                return mask;
            }

            void Invalidate() {
                analysis_.reset();
                local_.Invalidate();
            }

            void InvalidateAffected(llvm::ArrayRef< llvm::Instruction * > seeds) {
                analysis_.reset();
                local_.InvalidateAffected(seeds);
            }

            // The bits of its operand `use` demands: what the user reads of the
            // value, which another reader of the same value may read more of.
            uint64_t MaskOfUse(llvm::Use &use) {
                auto *type = llvm::dyn_cast< llvm::IntegerType >(use.get()->getType());
                if (type == nullptr || type->getBitWidth() > 64 || !llvm::isa< llvm::Instruction >(use.getUser())) {
                    return UINT64_MAX;
                }
                // A reader with no integer value of its own - a store, a call, a
                // branch - reads every bit; the analysis answers only for the
                // others.
                const auto *user = llvm::cast< llvm::Instruction >(use.getUser());
                if (!user->getType()->isIntegerTy() || user->getType()->getIntegerBitWidth() > 64) {
                    return Bitmask(type->getBitWidth());
                }
                if (!analysis_.has_value()) {
                    analysis_.emplace(f_, assumptions_, dominators_);
                    ++stats_.demanded_builds;
                }
                return analysis_->getDemandedBits(&use).getZExtValue() & Bitmask(type->getBitWidth());
            }

            // The function's dominator tree. The pass never changes the control
            // flow, so the one built for the analysis serves the whole run.
            const llvm::DominatorTree &Dominators() const { return dominators_; }

          private:
            std::array< uint64_t, 4 > Counters() const {
                return { local_.settled, local_.regions, local_.region_nodes, local_.declined };
            }

            // `DemandedBits::getDemandedBits(inst)` over the function as it is.
            //
            // Answered from the readers while that is cheap. Once the questions
            // since the last rewrite have visited as many instructions as the
            // function holds - which the detection sweep, asking about every
            // root, does - one whole-function build answers the rest of them
            // for less.
            llvm::APInt Demanded(llvm::Instruction *inst) {
                const bool local_is_cheaper =
                    !analysis_.has_value() && local_.work_this_epoch < function_size_;
                if (check_ || local_is_cheaper) {
                    if (auto local = local_.Get(inst)) {
                        if (check_) {
                            const llvm::APInt global = Global(inst);
                            if (global != *local) {
                                ++stats_.demanded_check_mismatches;
                                ReportMismatch(inst, *local, global);
                            }
                            ++stats_.demanded_check_compared;
                        }
                        return *local;
                    }
                }
                return Global(inst);
            }

            llvm::APInt Global(llvm::Instruction *inst) {
                if (!analysis_.has_value()) {
                    analysis_.emplace(f_, assumptions_, dominators_);
                    ++stats_.demanded_builds;
                }
                return analysis_->getDemandedBits(inst);
            }

            void ReportMismatch(
                llvm::Instruction *inst, const llvm::APInt &local, const llvm::APInt &global
            ) {
                static unsigned printed = 0;
                if (printed >= 20) {
                    return;
                }
                ++printed;
                llvm::errs() << "cobra: demanded-bits mismatch: " << f_.getName()
                             << ": local 0x" << llvm::utohexstr(local.getZExtValue())
                             << ", global 0x" << llvm::utohexstr(global.getZExtValue())
                             << " for" << *inst << "\n";
            }

            // What the readers of `inst` look at, following `freeze`.
            //
            // LLVM's demanded-bits analysis has no rule for `freeze` and falls
            // back to giving the operand every bit. That is the safe answer for
            // a transform that has to preserve the freeze, and the wrong one
            // for a reader that is asking what the value is *used* for: a
            // `freeze` is the identity bit for bit, so what its readers look at
            // is exactly what it looks at. One `freeze` between an expression
            // and the single bit that reads it is enough to make the expression
            // look read in full, which is the difference between a rewrite
            // costed on one bit and one that has to reproduce all sixty-four.
            uint64_t Through(llvm::Instruction *inst, unsigned depth) {
                const uint64_t own = Demanded(inst).getZExtValue()
                    & Bitmask(inst->getType()->getIntegerBitWidth());

                // Only worth asking when the analysis gave up, which for this
                // shape it does by handing back every bit.
                if (depth >= kMaxFreezeDepth || inst->use_empty()
                    || own != Bitmask(inst->getType()->getIntegerBitWidth()))
                {
                    return own;
                }

                uint64_t through = 0;
                for (llvm::User *user : inst->users()) {
                    auto *freeze = llvm::dyn_cast< llvm::FreezeInst >(user);
                    if (freeze == nullptr || freeze->getType() != inst->getType()) {
                        return own;
                    }
                    through |= Through(freeze, depth + 1);
                }
                return through & own;
            }

            // A chain of freezes over one value is degenerate; this only has to
            // be deep enough that the ordinary one or two do not hit it.
            static constexpr unsigned kMaxFreezeDepth = 8;

            // How many readers, transitively, a value may have before the
            // question is put to the whole-function analysis instead. A region
            // costs about what the whole-function analysis costs on that many
            // instructions, so past a few thousand the local answer stops
            // paying, and one whole-function build answers every question
            // until the next rewrite.
            static constexpr size_t kMaxLocalRegion = 4096;

          private:
            llvm::Function &f_;
            CobraStatistics &stats_;
            bool check_;
            llvm::AssumptionCache &assumptions_;
            llvm::DominatorTree &dominators_;
            LocalDemandedBits local_;
            uint64_t function_size_;
            std::optional< llvm::DemandedBits > analysis_;
        };



        // An expression as SSA: one line per distinct node, sharing named
        // rather than repeated. `Render` spells the tree out instead, and a node
        // with two readers appears twice in it, so the expressions CoBRA is slow
        // on - wide and deep, with heavy sharing - render into megabytes. This
        // is linear in the nodes, and it shows the sharing, which is the part
        // that explains the cost.
        const char *ExprKindName(Expr::Kind kind) {
            switch (kind) {
                case Expr::Kind::kConstant: return "const";
                case Expr::Kind::kVariable: return "var";
                case Expr::Kind::kAdd:      return "add";
                case Expr::Kind::kMul:      return "mul";
                case Expr::Kind::kAnd:      return "and";
                case Expr::Kind::kOr:       return "or";
                case Expr::Kind::kXor:      return "xor";
                case Expr::Kind::kNot:      return "not";
                case Expr::Kind::kNeg:      return "neg";
                case Expr::Kind::kShr:      return "shr";
                case Expr::Kind::kCmpEq:    return "cmp.eq";
                case Expr::Kind::kCmpUlt:   return "cmp.ult";
                case Expr::Kind::kCmpSlt:   return "cmp.slt";
            }
            return "?";
        }

        std::string RenderSSA(
            const Expr &root, const std::vector< std::string > &var_names, size_t max_nodes = 4096
        ) {
            std::unordered_map< const Expr *, size_t > numbering;
            std::vector< const Expr * > order;
            std::vector< std::pair< const Expr *, bool > > work{ { &root, false } };
            bool truncated = false;
            while (!work.empty()) {
                auto [node, expanded] = work.back();
                work.pop_back();
                if (expanded) {
                    if (numbering.contains(node)) {
                        continue;
                    }
                    numbering.emplace(node, order.size());
                    order.push_back(node);
                    continue;
                }
                if (numbering.contains(node)) {
                    continue;
                }
                if (order.size() + work.size() > max_nodes) {
                    truncated = true;
                    continue;
                }
                work.push_back({ node, true });
                for (const auto &child : node->children) {
                    work.push_back({ child.get(), false });
                }
            }

            std::string out;
            for (size_t index = 0; index < order.size(); ++index) {
                const auto *node = order[index];
                out += "\n    %" + std::to_string(index) + " = ";
                if (node->kind == Expr::Kind::kConstant) {
                    out += "const " + std::to_string(node->constant_val);
                } else if (node->kind == Expr::Kind::kVariable) {
                    out += "var ";
                    out += node->var_index < var_names.size() ? var_names[node->var_index]
                                                              : ("v" + std::to_string(node->var_index));
                } else {
                    out += ExprKindName(node->kind);
                    if (node->kind == Expr::Kind::kShr) {
                        out += " " + std::to_string(node->constant_val);
                    }
                    for (const auto &child : node->children) {
                        const auto found = numbering.find(child.get());
                        out += found != numbering.end() ? " %" + std::to_string(found->second) : " ?";
                    }
                }
            }
            if (truncated) {
                out += "\n    ... truncated at " + std::to_string(max_nodes) + " nodes";
            }
            out += "\n    root %" + std::to_string(numbering.at(&root));
            return out;
        }

        // ---- what the time was spent on -----------------------------------
        //
        // The pass is handed every MBA root a function holds, and it cannot see
        // from a root whether simplifying it is worth anything: the tree that
        // decides an address and the tree that feeds a dead flag word look the
        // same from below. Classifying each candidate by what reads it, and
        // adding the time up per class, is what turns "CoBRA is the slowest
        // pass" into a statement about which of its work pays.

        constexpr uint32_t ConsumerBit(CandidateConsumer consumer) {
            return 1U << static_cast< unsigned >(consumer);
        }

        // How many readers the classification may look at. It has to cost a
        // fraction of a solve, not be exact about a value a hundred
        // instructions read; the class of a value is decided by the first
        // reader that says what it is for, and that is almost always close.
        constexpr unsigned kMaxConsumerVisits = 96;

        // The classes the value under `root` reaches, as a bitmask.
        uint32_t ConsumerMask(const llvm::Instruction *root) {
            if (root->use_empty()) {
                return ConsumerBit(CandidateConsumer::kUnused);
            }

            uint32_t mask = 0;
            unsigned visits = 0;
            llvm::DenseSet< const llvm::Value * > seen;
            llvm::SmallVector< const llvm::Value *, 16 > work{ root };
            while (!work.empty() && visits < kMaxConsumerVisits) {
                const llvm::Value *value = work.pop_back_val();
                for (const llvm::User *user : value->users()) {
                    if (++visits >= kMaxConsumerVisits) {
                        break;
                    }
                    if (const auto *store = llvm::dyn_cast< llvm::StoreInst >(user)) {
                        mask |= ConsumerBit(
                            store->getValueOperand() == value ? CandidateConsumer::kStoredValue
                                                              : CandidateConsumer::kPointerOffset
                        );
                        continue;
                    }
                    // A load reads it as an address; a GEP and an `inttoptr`
                    // build one out of it, which is the `base + index * scale +
                    // displacement` an address simplification is meant to own.
                    if (llvm::isa< llvm::LoadInst >(user)
                        || llvm::isa< llvm::GetElementPtrInst >(user)
                        || llvm::isa< llvm::IntToPtrInst >(user))
                    {
                        mask |= ConsumerBit(CandidateConsumer::kPointerOffset);
                        continue;
                    }
                    if (llvm::isa< llvm::ICmpInst >(user)) {
                        mask |= ConsumerBit(CandidateConsumer::kCompared);
                        continue;
                    }
                    if (llvm::isa< llvm::ReturnInst >(user)) {
                        mask |= ConsumerBit(CandidateConsumer::kReturned);
                        continue;
                    }
                    if (llvm::isa< llvm::CallBase >(user)) {
                        mask |= ConsumerBit(CandidateConsumer::kCallArgument);
                        continue;
                    }
                    if (llvm::isa< llvm::CastInst >(user) || llvm::isa< llvm::PHINode >(user)
                        || llvm::isa< llvm::BinaryOperator >(user)
                        || llvm::isa< llvm::SelectInst >(user)
                        || llvm::isa< llvm::FreezeInst >(user))
                    {
                        if (seen.insert(user).second) {
                            work.push_back(user);
                        }
                        continue;
                    }
                    mask |= ConsumerBit(CandidateConsumer::kOther);
                }
            }
            return mask != 0 ? mask : ConsumerBit(CandidateConsumer::kOther);
        }

        // The class a candidate is counted under when it reaches several, most
        // valuable first.
        CandidateConsumer PrimaryConsumer(uint32_t mask) {
            for (const auto consumer :
                 { CandidateConsumer::kPointerOffset, CandidateConsumer::kCompared,
                   CandidateConsumer::kStoredValue, CandidateConsumer::kCallArgument,
                   CandidateConsumer::kReturned, CandidateConsumer::kOther,
                   CandidateConsumer::kUnused })
            {
                if ((mask & ConsumerBit(consumer)) != 0) {
                    return consumer;
                }
            }
            return CandidateConsumer::kOther;
        }

        struct StatisticsState
        {
            std::mutex mutex;
            bool enabled = false;
            CobraStatistics totals;
        };

        // Never destroyed: worker threads report into it (see `Speculation`).
        StatisticsState &Stats() {
            static auto *state = new StatisticsState;
            return *state;
        }

        // The verification ledger of `CobraStats.h`. Separate from the report's
        // state because it is kept when the report is off.
        struct VerificationState
        {
            std::mutex mutex;
            VerificationCounters counters;
        };

        VerificationState &VerificationLedger() {
            static auto *state = new VerificationState;
            return *state;
        }

        template< typename Update > void CountVerification(Update &&update) {
            auto &state = VerificationLedger();
            const std::lock_guard< std::mutex > lock(state.mutex);
            update(state.counters);
        }

        void Merge(CandidateClass &into, const CandidateClass &from) {
            into.candidates += from.candidates;
            into.solved += from.solved;
            into.nanoseconds += from.nanoseconds;
        }

        // A run accumulates into its own copy and merges once, so nothing on
        // the hot path touches shared state.
        void Accumulate(CobraStatistics &into, const CobraStatistics &run);

        void MergeStatistics(const CobraStatistics &run) {
            auto &state = Stats();
            const std::lock_guard< std::mutex > lock(state.mutex);
            Accumulate(state.totals, run);
        }

        void Accumulate(CobraStatistics &into, const CobraStatistics &run) {
            into.runs += run.runs;
            into.nanoseconds += run.nanoseconds;
            into.detect_nanoseconds += run.detect_nanoseconds;
            into.ladder_nanoseconds += run.ladder_nanoseconds;
            into.solve_nanoseconds += run.solve_nanoseconds;
            into.rebuild_nanoseconds += run.rebuild_nanoseconds;
            into.detected += run.detected;
            into.requeued += run.requeued;
            into.dead_roots += run.dead_roots;
            into.cache_hits += run.cache_hits;
            into.solved += run.solved;
            into.rejected_unsolved += run.rejected_unsolved;
            into.rejected_cost += run.rejected_cost;
            into.rejected_budget += run.rejected_budget;
            into.rewrites_reusing += run.rewrites_reusing;
            into.reused_instructions += run.reused_instructions;
            into.rewrites_fit_by_reuse += run.rewrites_fit_by_reuse;
            into.rejected_cached += run.rejected_cached;
            into.rejected_unverified += run.rejected_unverified;
            into.solved_nanoseconds += run.solved_nanoseconds;
            into.rejected_nanoseconds += run.rejected_nanoseconds;
            into.cache_nanoseconds += run.cache_nanoseconds;
            into.reaching_pointer_offset += run.reaching_pointer_offset;
            into.solved_reaching_pointer_offset += run.solved_reaching_pointer_offset;
            into.pointer_offset_nanoseconds += run.pointer_offset_nanoseconds;
            into.search_nanoseconds += run.search_nanoseconds;
            into.search_found += run.search_found;
            into.search_found_nanoseconds += run.search_found_nanoseconds;
            into.leaf_identities += run.leaf_identities;
            into.boolean_trees += run.boolean_trees;
            into.boolean_conditions += run.boolean_conditions;
            into.boolean_merged += run.boolean_merged;
            into.boolean_undecided += run.boolean_undecided;
            into.boolean_found += run.boolean_found;
            into.free_leaf_trees += run.free_leaf_trees;
            into.free_leaf_found += run.free_leaf_found;
            into.keyed_leaf_trees += run.keyed_leaf_trees;
            into.keyed_leaf_found += run.keyed_leaf_found;
            into.subterm_trees += run.subterm_trees;
            into.subterm_found += run.subterm_found;
            into.affine_trees += run.affine_trees;
            into.affine_found += run.affine_found;
            into.enumeration_nanoseconds += run.enumeration_nanoseconds;
            into.ring_attempted += run.ring_attempted;
            into.ring_proved += run.ring_proved;
            into.ring_nanoseconds += run.ring_nanoseconds;
            into.reader_flags_dropped += run.reader_flags_dropped;
            into.demanded_grew += run.demanded_grew;
            into.unreachable_roots += run.unreachable_roots;
            into.unavailable_leaves += run.unavailable_leaves;
            into.stale_trees += run.stale_trees;
            into.constant_readers_folded += run.constant_readers_folded;
            into.constant_roots_requeued += run.constant_roots_requeued;
            into.constant_trees_reread += run.constant_trees_reread;
            into.declined_no_expression += run.declined_no_expression;
            into.background_withdrawn_unneeded += run.background_withdrawn_unneeded;
            into.unknown_starved += run.unknown_starved;
            into.solver_calls += run.solver_calls;
            into.solver_nanoseconds += run.solver_nanoseconds;
            into.solver_proved_nanoseconds += run.solver_proved_nanoseconds;
            into.solver_refuted_nanoseconds += run.solver_refuted_nanoseconds;
            into.solver_unknown_nanoseconds += run.solver_unknown_nanoseconds;
            into.solver_unknown_skipped += run.solver_unknown_skipped;
            into.declined_loop_carried += run.declined_loop_carried;
            into.proved_over_budget += run.proved_over_budget;
            into.proved_over_budget_nanoseconds += run.proved_over_budget_nanoseconds;
            into.cached_over_budget += run.cached_over_budget;
            into.resolved_after_eviction += run.resolved_after_eviction;
            into.resolved_after_eviction_nanoseconds += run.resolved_after_eviction_nanoseconds;
            into.demanded_builds += run.demanded_builds;
            into.demanded_nanoseconds += run.demanded_nanoseconds;
            into.demanded_local_settled += run.demanded_local_settled;
            into.demanded_local_regions += run.demanded_local_regions;
            into.demanded_local_nodes += run.demanded_local_nodes;
            into.demanded_local_declined += run.demanded_local_declined;
            into.demanded_check_compared += run.demanded_check_compared;
            into.demanded_check_mismatches += run.demanded_check_mismatches;
            into.boundary_nanoseconds += run.boundary_nanoseconds;
            into.shared_nanoseconds += run.shared_nanoseconds;
            into.recut_nanoseconds += run.recut_nanoseconds;
            into.inner_nanoseconds += run.inner_nanoseconds;
            into.slice_nanoseconds += run.slice_nanoseconds;
            into.slice_asked += run.slice_asked;
            into.slice_proved += run.slice_proved;
            into.slice_refuted += run.slice_refuted;
            into.slice_unknown += run.slice_unknown;
            into.slice_claim_failed += run.slice_claim_failed;
            into.sum_group_nanoseconds += run.sum_group_nanoseconds;
            into.sum_group_roots += run.sum_group_roots;
            into.sum_group_split += run.sum_group_split;
            into.sum_group_groups += run.sum_group_groups;
            into.background_submitted += run.background_submitted;
            into.background_solved += run.background_solved;
            into.background_unknown += run.background_unknown;
            into.background_unknown_nanoseconds += run.background_unknown_nanoseconds;
            into.after_background_unknown_proved += run.after_background_unknown_proved;
            into.after_background_unknown_refuted += run.after_background_unknown_refuted;
            into.after_background_unknown_unknown += run.after_background_unknown_unknown;
            into.after_background_unknown_nanoseconds += run.after_background_unknown_nanoseconds;
            into.background_proofs_skipped += run.background_proofs_skipped;
            into.background_settled += run.background_settled;
            into.background_withdrawn += run.background_withdrawn;
            into.background_wait_nanoseconds += run.background_wait_nanoseconds;
            into.background_drain_nanoseconds += run.background_drain_nanoseconds;
            into.background_nanoseconds += run.background_nanoseconds;
            for (unsigned index = 0;
                 index < static_cast< unsigned >(CandidateConsumer::kCount); ++index)
            {
                Merge(into.by_consumer[index], run.by_consumer[index]);
            }
            for (unsigned index = 0; index < static_cast< unsigned >(CandidateOrigin::kCount);
                 ++index)
            {
                Merge(into.by_origin[index], run.by_origin[index]);
            }
            for (unsigned index = 0; index <= CobraStatistics::kMaxVariableRow; ++index) {
                Merge(into.by_variables[index], run.by_variables[index]);
            }
            for (unsigned index = 0; index < 2; ++index) {
                Merge(into.by_loop_phi[index], run.by_loop_phi[index]);
                Merge(into.by_loop_phi_constant_leaves[index], run.by_loop_phi_constant_leaves[index]);
                for (unsigned consumer = 0;
                     consumer < static_cast< unsigned >(CandidateConsumer::kCount); ++consumer)
                {
                    Merge(
                        into.by_loop_phi_consumer[index][consumer],
                        run.by_loop_phi_consumer[index][consumer]
                    );
                }
            }
        }

        // ---- where the time goes ------------------------------------------
        //
        // A single `CobraPass::run` on one obfuscated function has been
        // measured at over two minutes, and per-pass timing outside CoBRA can
        // only say that much: it cannot name the expression the time went into,
        // and without the expression there is nothing to fix.
        //
        // Why the last candidate this thread proposed was turned down, for the
        // slow report. A rejection is otherwise one word, and the word does
        // not say whether the search found nothing, found something the cost
        // gate refused, or was never run.
        std::string &RejectReason() {
            static thread_local std::string reason;
            return reason;
        }

        // Whether the last search this thread ran turned something down on a
        // proof that did not finish - two conditions the boolean reading could
        // not prove the same, say. A search that then finds nothing has not
        // shown there is nothing to find, so its "nothing" is neither cached
        // nor written on the root: both would make one timeout permanent.
        bool &RestedOnUnknown() {
            static thread_local bool unknown = false;
            return unknown;
        }

        // With `COBRA_SLOW_REPORT` set to a directory, every candidate whose
        // solve costs at least `COBRA_SLOW_MS` milliseconds (default 100) is
        // recorded there - what went in, what came out, what it cost, and the
        // shape of the tree - and the IR it was read from is written beside it
        // as a module holding one function, so the case can be re-run on its
        // own instead of by reproducing the workload that found it.
        struct SlowCandidateReport
        {
            bool enabled = false;
            std::string directory;
            uint64_t threshold_ms = 100;
            // Record a candidate holding at least this many variables whatever
            // it cost. Zero leaves the cost as the only trigger.
            uint32_t variable_floor = 0;

            // With `COBRA_ADDRESS_REPORT` set to a directory, every rewrite of
            // an expression that reaches an address is written there too.
            // Counting them says how much of the pass's time goes into
            // addresses; it does not say what they look like, and that is what
            // a cheaper pass dedicated to addresses has to be built against.
            std::string addresses;
            uint64_t address_cap = 200;
        };

        const SlowCandidateReport &SlowReport() {
            static const SlowCandidateReport report = [] {
                SlowCandidateReport out;
                if (const char *where = std::getenv("COBRA_ADDRESS_REPORT")) {
                    if (*where != '\0') {
                        out.addresses = where;
                        llvm::sys::fs::create_directories(out.addresses, true);
                        if (const char *cap = std::getenv("COBRA_ADDRESS_CAP")) {
                            out.address_cap = std::strtoull(cap, nullptr, 10);
                        }
                    }
                }
                const char *directory = std::getenv("COBRA_SLOW_REPORT");
                if (directory == nullptr || *directory == '\0') {
                    return out;
                }
                out.enabled   = true;
                out.directory = directory;
                llvm::sys::fs::create_directories(out.directory + "/verify", true);
                llvm::sys::fs::create_directories(out.directory + "/budget", true);
                if (const char *threshold = std::getenv("COBRA_SLOW_MS")) {
                    out.threshold_ms = std::strtoull(threshold, nullptr, 10);
                }
                if (const char *floor = std::getenv("COBRA_VARS_REPORT")) {
                    out.variable_floor = static_cast< uint32_t >(std::strtoul(floor, nullptr, 10));
                }
                return out;
            }();
            return report;
        }

        // `COBRA_REWRITE_LOG=<file>`: every rewrite the pass applies, one line
        // each - the root it replaces, the expression in and out, what the
        // rewrite emitted against its budget, and whether it was proved - so two
        // runs can be compared rewrite by rewrite. Below it, the IR: the tree
        // the root was read from, the instructions the rewrite built and the
        // ones it read in place of building them, which is what it was priced on.
        void LogRewrite(
            const MBACandidate &cand, const CandidateOutcome &outcome, size_t emitted, uint32_t budget,
            size_t cost, llvm::ArrayRef< llvm::Instruction * > built, llvm::ArrayRef< llvm::Instruction * > read
        ) {
            static const std::string path = [] {
                const char *where = std::getenv("COBRA_REWRITE_LOG");
                return where == nullptr ? std::string{} : std::string(where);
            }();
            if (path.empty()) {
                return;
            }
            static std::mutex mutex;
            const std::lock_guard< std::mutex > lock(mutex);
            std::error_code code;
            llvm::raw_fd_ostream log(
                path, code, llvm::sys::fs::CD_OpenAlways, llvm::sys::fs::FA_Write,
                llvm::sys::fs::OF_Append | llvm::sys::fs::OF_Text
            );
            if (code) {
                return;
            }
            // By position, not by `real_vars`: an outcome served from the cache
            // carries the names of the candidate that first solved it.
            std::vector< std::string > names = cand.var_names;
            if (!outcome.real_var_positions.empty()) {
                names.clear();
                for (const uint32_t position : outcome.real_var_positions) {
                    names.push_back(
                        position < cand.var_names.size() ? cand.var_names[position] : "?"
                    );
                }
            }
            log << cand.root->getFunction()->getName() << " | emitted " << emitted << " of " << budget
                << " (priced " << cost << ")" << (outcome.accepted_unknown ? " | unknown accepted" : "")
                << " | in " << (cand.expr ? RenderSSA(*cand.expr, cand.var_names) : std::string("?"))
                << " | out " << (outcome.expr ? RenderSSA(*outcome.expr, names) : std::string("?")) << "\n";
            const auto print = [&](const char *title, llvm::ArrayRef< llvm::Instruction * > instructions) {
                log << "  " << title << ":\n";
                for (const auto *inst : instructions) {
                    log << "  " << *inst << "\n";
                }
            };
            log << "  tree " << cand.tree_size << ", at its own width " << cand.own_width_tree_size << ", dying "
                << cand.dying_count << ", read at " << cand.bitwidth << " bits\n";
            print("ir", cand.tree);
            log << "  leaves:\n";
            for (size_t i = 0; i < cand.leaf_values.size(); ++i) {
                log << "    " << (i < cand.var_names.size() ? cand.var_names[i] : "?") << " =" << *cand.leaf_values[i]
                    << "\n";
            }
            print("built", built);
            print("read", read);
        }

        std::mutex &SlowReportMutex() {
            static std::mutex mutex;
            return mutex;
        }

        std::string PrintedValue(const llvm::Value *value) {
            std::string text;
            llvm::raw_string_ostream stream(text);
            value->print(stream);
            return text;
        }

        // The candidate's tree, as a module with one function: the leaves become
        // arguments and the root becomes the return value, so the expression can
        // be handed to `opt` or to CoBRA's own driver on its own.
        //
        // A tree that reaches across basic blocks is not written - a phi cannot
        // be cloned into a straight line, and the detector only ever looks
        // through one when every arm agrees - but it is still reported, with the
        // reason.
        std::string WriteCandidateModule(
            const MBACandidate &cand, const std::string &path, std::string &note
        ) {
            llvm::DenseMap< const llvm::Value *, unsigned > leaf_index;
            for (unsigned index = 0; index < cand.leaf_values.size(); ++index) {
                leaf_index.try_emplace(cand.leaf_values[index], index);
            }

            // The cone, deepest first, stopping at the leaves.
            std::vector< llvm::Instruction * > cone;
            unsigned promoted = 0;
            llvm::DenseSet< llvm::Instruction * > seen;
            std::vector< std::pair< llvm::Instruction *, bool > > work{
                { cand.root, false }
            };
            auto *block = cand.root->getParent();
            while (!work.empty()) {
                auto [inst, expanded] = work.back();
                work.pop_back();
                if (expanded) {
                    cone.push_back(inst);
                    continue;
                }
                if (!seen.insert(inst).second) {
                    continue;
                }
                work.push_back({ inst, true });
                for (auto &operand : inst->operands()) {
                    auto *value = operand.get();
                    if (leaf_index.contains(value) || llvm::isa< llvm::Constant >(value)) {
                        continue;
                    }
                    // Anything the root's own block does not compute becomes an
                    // argument: a value from another block, and a phi, which is
                    // where the tree left the block in the first place. The
                    // expression is then a straight line that can be run on its
                    // own, and `promoted` says how much of it came from outside.
                    if (auto *operand_inst = llvm::dyn_cast< llvm::Instruction >(value)) {
                        if (operand_inst->getParent() == block
                            && !llvm::isa< llvm::PHINode >(operand_inst))
                        {
                            work.push_back({ operand_inst, false });
                            continue;
                        }
                        ++promoted;
                    }
                    leaf_index.try_emplace(value, static_cast< unsigned >(leaf_index.size()));
                }
            }

            // One argument per leaf, in a stable order.
            std::vector< const llvm::Value * > leaves(leaf_index.size(), nullptr);
            for (const auto &entry : leaf_index) {
                if (entry.second < leaves.size()) {
                    leaves[entry.second] = entry.first;
                }
            }
            std::vector< llvm::Type * > argument_types;
            for (const auto *leaf : leaves) {
                argument_types.push_back(
                    leaf != nullptr ? leaf->getType() : cand.root->getType()
                );
            }

            auto &context = cand.root->getContext();
            auto module   = std::make_unique< llvm::Module >("cobra.slow", context);
            module->setDataLayout(cand.root->getModule()->getDataLayout());
            module->setTargetTriple(cand.root->getModule()->getTargetTriple());
            auto *type = llvm::FunctionType::get(cand.root->getType(), argument_types, false);
            auto *function =
                llvm::Function::Create(type, llvm::GlobalValue::ExternalLinkage, "cobra_slow", module.get());
            auto *entry = llvm::BasicBlock::Create(context, "entry", function);
            llvm::IRBuilder<> builder(entry);

            llvm::DenseMap< const llvm::Value *, llvm::Value * > mapping;
            for (unsigned index = 0; index < leaves.size(); ++index) {
                if (leaves[index] != nullptr) {
                    mapping[leaves[index]] = function->getArg(index);
                }
            }

            llvm::Value *result = nullptr;
            for (auto *inst : cone) {
                auto *clone = inst->clone();
                clone->setName("");
                for (unsigned index = 0; index < clone->getNumOperands(); ++index) {
                    auto *operand = clone->getOperand(index);
                    if (llvm::isa< llvm::Constant >(operand)) {
                        continue;
                    }
                    const auto mapped = mapping.find(operand);
                    if (mapped == mapping.end()) {
                        clone->deleteValue();
                        note = "tree reads a value the cone does not cover";
                        return {};
                    }
                    clone->setOperand(index, mapped->second);
                }
                builder.Insert(clone);
                mapping[inst] = clone;
                result        = clone;
            }
            if (result == nullptr) {
                note = "empty tree";
                return {};
            }
            builder.CreateRet(result);

            std::error_code code;
            llvm::raw_fd_ostream out(path, code);
            if (code) {
                note = "could not write: " + code.message();
                return {};
            }
            module->print(out, nullptr);
            note = std::to_string(promoted) + " value(s) promoted to arguments, "
                 + std::to_string(cone.size()) + " instruction(s) in line";
            return path;
        }

        void RecordCandidate(
            const std::string &directory, uint64_t &sequence, const llvm::Function &f,
            const MBACandidate &cand, const CandidateOutcome *outcome, uint64_t milliseconds,
            const char *verdict
        ) {
            const std::lock_guard< std::mutex > lock(SlowReportMutex());
            const uint64_t index = ++sequence;

            std::string note;
            const std::string module_path = WriteCandidateModule(
                cand, directory + "/cobra-slow-" + std::to_string(index) + ".ll", note
            );

            std::error_code code;
            llvm::raw_fd_ostream log(
                directory + "/cobra-slow.log", code, llvm::sys::fs::CD_OpenAlways,
                llvm::sys::fs::FA_Write, llvm::sys::fs::OF_Append | llvm::sys::fs::OF_Text
            );
            if (code) {
                return;
            }
            log << "## candidate " << index << "\n";
            log << "milliseconds   " << milliseconds << "\n";
            log << "verdict        " << verdict << "\n";
            if (!RejectReason().empty()) {
                log << "reason         " << RejectReason() << "\n";
            }
            log << "signature      [";
            for (size_t i = 0; i < cand.sig.size(); ++i) {
                log << (i ? ", " : "") << cand.sig[i];
            }
            log << "]\n";
            log << "function       " << f.getName() << "\n";
            log << "bitwidth       " << cand.bitwidth << "\n";
            log << "tree-size      " << cand.tree_size << "\n";
            log << "dying-count    " << cand.dying_count << "\n";
            if (IsSharedCutLimit(cand.node_limit)) {
                log << "node-limit     shared values, rung " << kSharedCutLimit - cand.node_limit
                    << "\n";
            } else {
                log << "node-limit     " << cand.node_limit << "\n";
            }
            log << "variables      " << cand.var_names.size() << "\n";
            if (cand.expr) {
                // The tree as the solve reads it: its node count, which can be far
                // above `tree-size` once the IR's sharing is expanded, and whether
                // a comparison in it makes the proof the only check there is.
                log << "expr-nodes     " << CountNodes(*cand.expr)
                    << (ContainsComparison(*cand.expr) ? ", holds a comparison" : "") << "\n";
            }
            log << "consumer       " << NameOf(PrimaryConsumer(ConsumerMask(cand.root))) << "\n";
            log << "root           " << PrintedValue(cand.root) << "\n";
            if (cand.expr) {
                log << "expression-in  " << RenderSSA(*cand.expr, cand.var_names) << "\n";
            }
            if (outcome != nullptr && outcome->expr) {
                const auto &names = outcome->real_vars.empty() ? cand.var_names : outcome->real_vars;
                log << "expression-out " << RenderSSA(*outcome->expr, names) << "\n";
            } else {
                log << "expression-out <none>\n";
            }
            if (!module_path.empty()) {
                log << "module         " << module_path << "\n";
                if (!note.empty()) {
                    log << "cone           " << note << "\n";
                }
            } else if (!note.empty()) {
                log << "module         <not written: " << note << ">\n";
            }
            log << "\n";
        }

        // 128-bit deterministic structural hasher (SplitMix64 + FNV-1a). Encodes
        // any candidate + options into 22 URL-safe base64 chars — fitting strictly
        // inside libc++'s 22-byte Small String Optimization buffer (0 heap
        // allocations per lookup!) while remaining build/process deterministic for
        // `SaveUnknownMemo` / `RestoreUnknownMemo`.
        struct StructuralHash128
        {
            uint64_t h1 = 0xCBF29CE484222325ULL;
            uint64_t h2 = 0x9E3779B97F4A7C15ULL;

            void Mix(uint64_t v) {
                h1 = (h1 ^ v) * 0x100000001B3ULL;
                uint64_t z = h2 + v + 0x9E3779B97F4A7C15ULL;
                z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
                z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
                h2 = z ^ (z >> 31);
            }

            void MixExpr(const Expr &expr) {
                Mix(static_cast< uint64_t >(expr.kind) | (static_cast< uint64_t >(expr.children.size()) << 8));
                if (expr.kind == Expr::Kind::kConstant || expr.kind == Expr::Kind::kShr) {
                    Mix(expr.constant_val);
                } else if (expr.kind == Expr::Kind::kVariable) {
                    Mix(expr.var_index);
                }
                for (const auto &child : expr.children) {
                    MixExpr(*child);
                }
                Mix(0xA5A5A5A55A5A5A5AULL);
            }

            std::string ToKey() const {
                static constexpr char kAlpha[] =
                    "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz-_";
                std::string out(22, '0');
                uint64_t lo = h1;
                uint64_t hi = h2;
                for (int i = 0; i < 11; ++i) {
                    out[static_cast< size_t >(i)] = kAlpha[lo & 63U];
                    lo >>= 6;
                }
                for (int i = 0; i < 11; ++i) {
                    out[static_cast< size_t >(11 + i)] = kAlpha[hi & 63U];
                    hi >>= 6;
                }
                return out;
            }
        };

        uint64_t StableHash(std::string_view text) {
            uint64_t hash = 0xCBF29CE484222325ULL;
            for (const char ch : text) {
                hash = (hash ^ static_cast< unsigned char >(ch)) * 0x100000001B3ULL;
            }
            return hash;
        }

        std::string CandidateKey(const MBACandidate &cand, const CobraPassOptions &options) {
            if (cand.expr == nullptr) {
                static std::atomic< uint64_t > unshared{ 0 };
                StructuralHash128 h;
                h.Mix(0x554E534841524544ULL);
                h.Mix(unshared.fetch_add(1, std::memory_order_relaxed));
                return h.ToKey();
            }
            StructuralHash128 h;
            h.Mix(cand.bitwidth);
            h.Mix(cand.demanded_mask);
            h.Mix(options.max_vars);
            h.Mix(options.z3_settings.timeout_ms);
            h.Mix(static_cast< uint64_t >(options.z3_settings.unknown_result_mode)
                  | (static_cast< uint64_t >(options.z3_settings.rewrite_level) << 8)
                  | (static_cast< uint64_t >(options.z3_settings.strategy) << 16)
                  | (static_cast< uint64_t >(options.z3_settings.sweep ? 1U : 0U) << 24)
                  | (static_cast< uint64_t >(options.z3_verify ? 1U : 0U) << 25));
            h.Mix(static_cast< uint64_t >(options.enabled_families));
            // Only flags that actually alter solving or verification belong in
            // CandidateKey; detection/reconstruction-only flags (read_conditions,
            // cut_wide_roots, shared_cut_wide_roots, dominating_cut_wide_roots,
            // narrow_wide_products, read_narrow_roots_wide, two_valued_selects,
            // unblock_shared_values, read_bit_intrinsics) do not change the
            // candidate outcome and excluding them preserves cache hits across
            // walk -> final CoBRA passes.
            const uint64_t flags =
                (uint64_t{ options.boolean_variables } << 0)
                | (uint64_t{ options.subterm_reading } << 1)
                | (uint64_t{ options.affine_reading } << 2)
                | (uint64_t{ IsBooleanCutLimit(cand.node_limit) } << 3)
                | (uint64_t{ cand.comparison_free_only } << 4)
                | (static_cast< uint64_t >(options.constant_product_reading) << 8)
                | (static_cast< uint64_t >(options.z3_settings.constant_products) << 12);
            h.Mix(flags);
            h.Mix(StableHash(options.z3_settings.llvm_passes));
            h.Mix(cand.var_names.size());
            h.MixExpr(*cand.expr);
            return h.ToKey();
        }

        // CobraPass is constructed fresh for every pass-manager build, and
        // hosts commonly re-optimize overlapping IR many times per lifting
        // session, so the same MBA trees are rediscovered and re-solved over
        // and over. The cache therefore outlives individual pass instances.
        // Entries are keyed purely on candidate content, which makes them
        // valid across functions and modules alike.
        class OutcomeCache
        {
          public:
            // A null entry records a candidate that every gate rejected; a
            // missing entry means the candidate has not been solved yet.
            // Entries are handed out as shared_ptr so a hit stays valid even
            // if the cache is trimmed afterwards.
            using Entry = std::shared_ptr< const CandidateOutcome >;

            // An entry served from the old generation is moved into the young
            // one, so that what is still being asked for survives the next
            // rotation instead of being dropped with what is not.
            std::optional< Entry > Find(const std::string &key) {
                {
                    const std::shared_lock< std::shared_mutex > lock(mutex_);
                    if (auto it = young_.find(key); it != young_.end()) {
                        return it->second;
                    }
                    if (!old_.contains(key)) {
                        return std::nullopt;
                    }
                }
                const std::unique_lock< std::shared_mutex > lock(mutex_);
                if (auto it = young_.find(key); it != young_.end()) {
                    return it->second;
                }
                if (auto it = old_.find(key); it != old_.end()) {
                    Entry entry = it->second;
                    old_.erase(it);
                    if (young_.size() >= kGeneration) {
                        old_ = std::move(young_);
                        young_.clear();
                    }
                    young_.emplace(key, entry);
                    return entry;
                }
                return std::nullopt;
            }

            Entry Insert(const std::string &key, Entry entry) {
                // `COBRA_CACHE_DEBUG=1`: what is being remembered, and why.
                // A candidate the loop reports as `rejected (cached)` was
                // turned down somewhere the per-candidate report does not
                // reach, and without this there is no way to see where.
                static const bool trace = std::getenv("COBRA_CACHE_DEBUG") != nullptr;
                if (trace) {
                    llvm::errs() << "cobra: cache insert " << (entry == nullptr ? "rejected" : "solved")
                                 << (RejectReason().empty() ? "" : " (" + RejectReason() + ")") << " key "
                                 << key << "\n";
                }
                const std::unique_lock< std::shared_mutex > lock(mutex_);
                // A solved entry is a rewrite something proved; a null entry is
                // only "nothing was found this time". The two are not
                // interchangeable, and the same key receives both - the loop
                // and a worker can each reach the same expression, and the
                // search is not a function of the key alone once a proof can
                // time out. Letting the second overwrite the first threw away
                // a proved rewrite and replaced it with a refusal that every
                // later encounter was then served.
                //
                // The same holds one step up: a rewrite proved is worth more
                // than one only proposed, which the next encounter has to prove
                // again - and, if that proof runs out of time where the first
                // did not, loses. So an entry is only ever replaced by one that
                // knows more: proved over proposed over refused.
                const auto rank = [](const Entry &e) { return e == nullptr ? 0 : e->verified ? 2 : 1; };
                for (auto *table : { &young_, &old_ }) {
                    if (auto it = table->find(key); it != table->end() && rank(it->second) > rank(entry)) {
                        return it->second;
                    }
                }
                if (young_.size() >= kGeneration) {
                    old_ = std::move(young_);
                    young_.clear();
                }
                young_.insert_or_assign(key, entry);
                // Report-only bookkeeping; bounded like the entries themselves.
                if (ever_inserted_.size() >= kMaxTracked) {
                    ever_inserted_.clear();
                }
                ever_inserted_.insert(std::hash< std::string >{}(key));
                return entry;
            }

            // Whether `key` was inserted once and has since been dropped. Only
            // the report asks, to say what the size limit costs in re-solves.
            bool WasEvicted(const std::string &key) const {
                const std::shared_lock< std::shared_mutex > lock(mutex_);
                return !young_.contains(key) && !old_.contains(key)
                    && ever_inserted_.contains(std::hash< std::string >{}(key));
            }

            // ---- proofs that did not finish ------------------------------------------
            //
            // A third state, and it has to be a third state. A proof the solver could not
            // finish says nothing about the rewrite, so it must never become a `nullptr`
            // entry: that is a refusal, and every later encounter would be served it. But
            // leaving *no* trace at all - which is what this did - means the identical
            // query is asked again on the next run, and the next, each time running the
            // whole budget out.
            //
            // Measured by replaying one large obfuscated function through a host's
            // optimization pipeline, 11 runs: of 128.41 s spent in the solver, **121.49 s was
            // spent on queries that came back UNKNOWN** - and `cobra-unknown-as-unsat` is
            // off, so not one of them could ever have produced a rewrite. The same
            // expressions, every run.
            //
            // So the question is remembered as having run out of time, together with the
            // budget it ran out of. `CandidateKey` mixes in `z3_settings.timeout_ms`, but the
            // proof's budget is that times a scale read from the candidate's IR tree size
            // (`ProofBudgetScale`), which the key does not describe: two candidates with the
            // same key can be given different budgets. A question is therefore skipped only
            // when it already ran out of a budget at least as large as the one it would be
            // given now, which is what keeps the original concern ("one timeout and the tree
            // is never examined again, however much budget a later run would have given it")
            // true. Nothing is written into the IR, so nothing travels with it, and the entry
            // is never served as an outcome - `Find` cannot see it.
            void RecordUnknown(const std::string &key, uint32_t scale) {
                const std::unique_lock< std::shared_mutex > lock(mutex_);
                if (unknown_.size() >= kMaxUnknown) {
                    unknown_.clear();
                }
                auto &recorded = unknown_[key];
                recorded       = std::max(recorded, scale);
            }

            // Records that the rewrite cached under `key` was refuted: the
            // enumeration or the solver found an input it gets wrong.
            //
            // `Insert` will not let a refusal displace a non-null entry, which
            // is right for a *proved* rewrite and wrong for the unverified
            // proposal the proof just refuted: kept, it is served to the next
            // candidate with this key, which rebuilds the rewrite and proves it
            // wrong again, and the one after that. A refutation is definite, so
            // it replaces the proposal; a proved rewrite is still never
            // displaced.
            void Refute(const std::string &key) {
                {
                    const std::unique_lock< std::shared_mutex > lock(mutex_);
                    for (auto *generation : { &young_, &old_ }) {
                        if (auto it = generation->find(key);
                            it != generation->end() && it->second != nullptr && !it->second->verified)
                        {
                            it->second = nullptr;
                        }
                    }
                }
                Insert(key, nullptr);
            }

            // Whether a proof of this exact question has already run out of a budget at
            // least as large as `scale` gives it.
            bool WasUnknown(const std::string &key, uint32_t scale) const {
                const std::shared_lock< std::shared_mutex > lock(mutex_);
                const auto found = unknown_.find(key);
                return found != unknown_.end() && found->second >= scale;
            }

            // Which of those a worker thread recorded, for the report alone: it says
            // whether the loop, had it asked again, would have done any better.
            // The memo of questions that ran out of budget, for `SaveUnknownMemo`.
            std::vector< std::pair< std::string, uint32_t > > Unknowns() const {
                const std::shared_lock< std::shared_mutex > lock(mutex_);
                return { unknown_.begin(), unknown_.end() };
            }

            std::vector< std::string > BackgroundUnknowns() const {
                const std::shared_lock< std::shared_mutex > lock(mutex_);
                return { background_unknown_.begin(), background_unknown_.end() };
            }

            void RestoreUnknowns(
                const std::vector< std::pair< std::string, uint32_t > > &unknowns,
                const std::vector< std::string > &background
            ) {
                const std::unique_lock< std::shared_mutex > lock(mutex_);
                unknown_.clear();
                unknown_.insert(unknowns.begin(), unknowns.end());
                background_unknown_.clear();
                background_unknown_.insert(background.begin(), background.end());
            }

            void MarkBackgroundUnknown(const std::string &key) {
                const std::unique_lock< std::shared_mutex > lock(mutex_);
                if (background_unknown_.size() >= kMaxUnknown) {
                    background_unknown_.clear();
                }
                background_unknown_.insert(key);
            }

            bool WasBackgroundUnknown(const std::string &key) const {
                const std::shared_lock< std::shared_mutex > lock(mutex_);
                return background_unknown_.contains(key);
            }

          private:
            // Bound the footprint on very large modules. The cache is two
            // generations: when the young one fills up it becomes the old one
            // and the previous old one is dropped, so an entry survives at
            // least one whole generation after it was written. Clearing
            // everything at once, as the cache used to, dropped the entries
            // the pass was about to ask for together with the stale ones - over
            // one long workload a third of every solve was a candidate solved
            // before and forgotten. An entry is a key of a few hundred bytes
            // and a small expression, so this is tens of megabytes at most.
            static constexpr size_t kGeneration = 32768;
            static constexpr size_t kMaxTracked = size_t{ 1 } << 20;

            // Dropped whole when it fills rather than aged in generations: an entry here
            // only ever saves a timeout, so losing one costs the budget once instead of
            // costing a rewrite.
            static constexpr size_t kMaxUnknown = size_t{ 1 } << 18;

            mutable std::shared_mutex mutex_;
            std::unordered_map< std::string, Entry > young_;
            std::unordered_map< std::string, Entry > old_;
            std::unordered_set< size_t > ever_inserted_;
            // The questions whose proof ran out of its budget, by the same content key the
            // outcomes use. Deliberately not an `Entry`: an outcome is served to callers
            // and a `nullptr` outcome is a refusal, which this must never become.
            // The budget scale each one ran out of (see `RecordUnknown`).
            std::unordered_map< std::string, uint32_t > unknown_;
            std::unordered_set< std::string > background_unknown_;
        };

        // Never destroyed: worker threads write to it (see `Speculation`).
        OutcomeCache &SharedOutcomeCache() {
            static auto *cache = new OutcomeCache;
            return *cache;
        }

        // Fingerprints recorded in the IR outlive the pass instance that wrote
        // them, so they have to say which configuration produced them. Folding
        // every setting that can change a candidate's fate into one tag lets a
        // reconfigured run ignore records it must not trust, without having to
        // walk the module to erase them.
        uint64_t OptionsTag(const CobraPassOptions &options) {
            const auto mix = [](uint64_t hash, uint64_t value) {
                constexpr uint64_t kGoldenRatio = 0x9E3779B97F4A7C15ULL;
                return hash ^ (value + kGoldenRatio + (hash << 6) + (hash >> 2));
            };

            uint64_t tag = mix(0, options.max_vars);
            tag          = mix(tag, options.min_ast_size);
            tag          = mix(tag, options.max_recut_nodes);
            tag          = mix(tag, options.max_recut_vars);
            tag          = mix(tag, options.max_shared_cuts);
            tag          = mix(tag, options.max_tree_nodes);
            tag          = mix(tag, options.z3_verify ? 1 : 0);
            tag          = mix(tag, options.z3_settings.timeout_ms);
            tag = mix(tag, static_cast< uint64_t >(options.z3_settings.unknown_result_mode));
            tag = mix(tag, options.z3_settings.rewrite_level);
            tag = mix(tag, static_cast< uint64_t >(options.z3_settings.strategy));
            tag = mix(tag, options.z3_settings.sweep ? 1 : 0);
            tag = mix(tag, static_cast< uint64_t >(options.enabled_families));
            tag = mix(tag, static_cast< uint64_t >(options.cost_model));
            tag = mix(tag, StableHash(options.z3_settings.llvm_passes));
            tag = mix(tag, static_cast< uint64_t >(options.leaf_freezing));
            tag = mix(tag, options.boolean_variables ? 1 : 0);
            tag = mix(tag, options.read_conditions ? 1 : 0);
            tag = mix(tag, options.cut_wide_roots ? 1 : 0);
            tag = mix(tag, options.shared_cut_wide_roots ? 1 : 0);
            tag = mix(tag, options.dominating_cut_wide_roots ? 1 : 0);
            tag = mix(tag, options.real_input_reading ? 1 : 0);
            tag = mix(tag, options.real_inputs_only ? 1 : 0);
            tag = mix(tag, options.narrow_wide_products ? 1 : 0);
            tag = mix(tag, options.subterm_reading ? 1 : 0);
            tag = mix(tag, options.affine_reading ? 1 : 0);
            tag = mix(tag, options.read_narrow_roots_wide ? 1 : 0);
            tag = mix(tag, options.two_valued_selects ? 1 : 0);
            tag = mix(tag, options.unblock_shared_values ? 1 : 0);
            tag = mix(tag, options.read_bit_intrinsics ? 1 : 0);
            // The handling of products by constants, mixed in only away from the
            // defaults: a record written before these settings existed was
            // written under them, and stays valid.
            if (options.constant_product_reading != ConstantProductReading::kOverProducts) {
                tag = mix(tag, 0x50524F44ULL + static_cast< uint64_t >(options.constant_product_reading));
            }
            if (options.z3_settings.constant_products != ConstantProductEncoding::kRelated) {
                tag = mix(tag, 0x454E434FULL + static_cast< uint64_t >(options.z3_settings.constant_products));
            }
            if (options.prioritize_tier_a_recuts) {
                tag = mix(tag, 0x54494552ULL);
            }
            // What the records mean changes with the pass itself as well as
            // with its settings: a host that keeps `!cobra.mba` on IR it saves
            // and loads again must not read a verdict an older build wrote
            // under another fingerprint or another set of techniques. Bumped
            // whenever either changes.
            constexpr uint64_t kRecordVersion = 8;
            tag = mix(tag, kRecordVersion);
            return tag;
        }

        // Why a solve ended the way it did. The two rejections are worth
        // telling apart in the report: one says the search found nothing, the
        // other says it found something and the answer was no smaller, and
        // only the first is a missing capability.
        enum class SolveVerdict : uint8_t { kSolved, kUnsolved, kNotCheaper };


        // Which bits of each variable `expr` can see, read off the tree.
        // Generalizes beyond contiguous low masks (`(1 << w) - 1`) to arbitrary
        // constant bitmasks `var & M` so expressions like `(x & 0xFF00)` still
        // enumerate over their 8 active bits instead of calling the SMT solver.
        void ReadUsedMasks(const Expr &expr, uint32_t bitwidth, std::vector< uint64_t > &masks) {
            const uint64_t full = Bitmask(bitwidth);
            const auto note = [&](uint32_t variable, uint64_t used_mask) {
                if (variable >= masks.size()) {
                    masks.resize(variable + 1, 0);
                }
                masks[variable] |= (used_mask & full);
            };

            std::vector< const Expr * > pending{ &expr };
            while (!pending.empty()) {
                const Expr *node = pending.back();
                pending.pop_back();
                if (node->kind == Expr::Kind::kVariable) {
                    note(node->var_index, full);
                    continue;
                }
                if (node->kind == Expr::Kind::kAnd && node->children.size() == 2) {
                    const Expr &lhs = *node->children[0];
                    const Expr &rhs = *node->children[1];
                    if (lhs.kind == Expr::Kind::kVariable && rhs.kind == Expr::Kind::kConstant) {
                        note(lhs.var_index, rhs.constant_val);
                        continue;
                    }
                    if (rhs.kind == Expr::Kind::kVariable && lhs.kind == Expr::Kind::kConstant) {
                        note(rhs.var_index, lhs.constant_val);
                        continue;
                    }
                }
                for (const auto &child : node->children) {
                    pending.push_back(child.get());
                }
            }
        }

        // Deposit the low `popcount(mask)` bits of `packed` into the bit positions
        // set in `mask` (software PDEP).
        uint64_t ScatterBits(uint64_t packed, uint64_t mask) {
            if ((mask & (mask + 1)) == 0) {
                return packed & mask;
            }
            uint64_t result = 0;
            uint64_t m      = mask;
            while (m != 0) {
                const uint64_t lsb = m & (~m + 1);
                if ((packed & 1ULL) != 0) {
                    result |= lsb;
                }
                packed >>= 1;
                m &= (m - 1);
            }
            return result;
        }

        std::optional< bool > DecideByEnumeration(
            const Expr &lhs, const Expr &rhs, uint32_t num_vars, uint32_t bitwidth
        ) {
            constexpr uint32_t kMaxInputBits   = 20;
            constexpr uint64_t kMaxEvaluations = uint64_t{ 1 } << 27;

            std::vector< uint64_t > used_masks(num_vars, 0);
            ReadUsedMasks(lhs, bitwidth, used_masks);
            ReadUsedMasks(rhs, bitwidth, used_masks);
            std::vector< uint32_t > widths(used_masks.size(), 0);
            uint32_t input_bits = 0;
            for (size_t v = 0; v < used_masks.size(); ++v) {
                widths[v] = static_cast< uint32_t >(std::popcount(used_masks[v]));
                input_bits += widths[v];
                if (input_bits > kMaxInputBits) {
                    return std::nullopt;
                }
            }

            const uint64_t nodes = CountNodes(lhs) + CountNodes(rhs);
            if ((nodes << input_bits) > kMaxEvaluations) {
                return std::nullopt;
            }

            const auto compiled_lhs = CompileExpr(lhs, bitwidth);
            const auto compiled_rhs = CompileExpr(rhs, bitwidth);
            const size_t nvars      = widths.size();
            const uint64_t inputs   = uint64_t{ 1 } << input_bits;
            if (inputs >= 8) {
                std::vector< uint64_t > var_lanes(nvars * 8, 0);
                std::vector< uint64_t > stack_lhs;
                std::vector< uint64_t > stack_rhs;
                uint64_t out_lhs[8];
                uint64_t out_rhs[8];
                for (uint64_t base = 0; base < inputs; base += 8) {
                    for (uint64_t lane = 0; lane < 8; ++lane) {
                        uint64_t rest = base + lane;
                        for (size_t variable = 0; variable < nvars; ++variable) {
                            const uint32_t w    = widths[variable];
                            const uint64_t bits = w == 0 ? 0ULL : (rest & Bitmask(w));
                            var_lanes[variable * 8 + lane] = ScatterBits(bits, used_masks[variable]);
                            rest >>= w;
                        }
                    }
                    EvalCompiledExprBatch8(compiled_lhs, var_lanes.data(), out_lhs, stack_lhs);
                    EvalCompiledExprBatch8(compiled_rhs, var_lanes.data(), out_rhs, stack_rhs);
                    for (size_t lane = 0; lane < 8; ++lane) {
                        if (out_lhs[lane] != out_rhs[lane]) {
                            return false;
                        }
                    }
                }
                return true;
            }
            std::vector< uint64_t > values(nvars, 0);
            std::vector< uint64_t > stack_lhs;
            std::vector< uint64_t > stack_rhs;
            for (uint64_t input = 0; input < inputs; ++input) {
                uint64_t rest = input;
                for (size_t variable = 0; variable < nvars; ++variable) {
                    const uint32_t w    = widths[variable];
                    const uint64_t bits = w == 0 ? 0ULL : (rest & Bitmask(w));
                    values[variable]    = ScatterBits(bits, used_masks[variable]);
                    rest >>= w;
                }
                if (EvalCompiledExpr(compiled_lhs, values, stack_lhs)
                    != EvalCompiledExpr(compiled_rhs, values, stack_rhs))
                {
                    return false;
                }
            }
            return true;
        }

#ifdef COBRA_HAS_Z3
        // `CobraPassOptions::boolean_variables`: a tree read with every condition
        // in it as a variable that is 0 or 1.
        namespace boolean_reading {

            // At most how many of the low bits of `expr` can be set, on any input
            // of a tree `bw` wide.
            uint32_t SignificantBits(const Expr &expr, uint32_t bw) {
                switch (expr.kind) {
                    case Expr::Kind::kConstant:
                        return static_cast< uint32_t >(std::bit_width(expr.constant_val & Bitmask(bw)));
                    case Expr::Kind::kCmpEq:
                    case Expr::Kind::kCmpUlt:
                    case Expr::Kind::kCmpSlt:
                        return 1;
                    case Expr::Kind::kAnd:
                        return std::min(
                            SignificantBits(*expr.children[0], bw), SignificantBits(*expr.children[1], bw)
                        );
                    case Expr::Kind::kOr:
                    case Expr::Kind::kXor:
                        return std::max(
                            SignificantBits(*expr.children[0], bw), SignificantBits(*expr.children[1], bw)
                        );
                    case Expr::Kind::kShr: {
                        const uint32_t bits = SignificantBits(*expr.children[0], bw);
                        return bits > expr.constant_val ? bits - static_cast< uint32_t >(expr.constant_val) : 0;
                    }
                    default:
                        return bw;
                }
            }

            bool HasVariable(const Expr &expr) {
                if (expr.kind == Expr::Kind::kVariable) {
                    return true;
                }
                return llvm::any_of(expr.children, [](const auto &child) { return HasVariable(*child); });
            }

            bool HasVariableOutsideComparison(const Expr &expr) {
                if (IsComparison(expr.kind)) {
                    return false;
                }
                if (expr.kind == Expr::Kind::kVariable) {
                    return true;
                }
                return llvm::any_of(expr.children, [](const auto &child) {
                    return HasVariableOutsideComparison(*child);
                });
            }

            // A condition: a comparison, the top bit of a logical shift (`x >> (w - 1)`),
            // or a single extracted bit from a shift (`(x >> k) & 1`). Each is 0 or 1 on
            // every input. One over constants alone is left to constant folding.
            // Never swallow a compound expression built over an inner comparison (such as
            // `select(cmp, 2048, 0) >> 11`): recursing exposes `cmp` so the outer shift
            // and select simplify directly to `cmp` / `cmp ^ 1`.
            bool IsCondition(const Expr &expr, uint32_t bw) {
                if (!HasVariable(expr)) {
                    return false;
                }
                if (IsComparison(expr.kind)) {
                    return true;
                }
                if (expr.kind == Expr::Kind::kShr && expr.constant_val >= 1
                    && SignificantBits(*expr.children[0], bw) == expr.constant_val + 1)
                {
                    if (ContainsComparison(*expr.children[0])
                        && (expr.constant_val + 1 < bw
                            || !HasVariableOutsideComparison(*expr.children[0])))
                    {
                        return false;
                    }
                    return true;
                }
                if (expr.kind == Expr::Kind::kAnd) {
                    const uint64_t mask = Bitmask(bw);
                    for (size_t side = 0; side < 2; ++side) {
                        const Expr &c = *expr.children[side];
                        const Expr &v = *expr.children[1 - side];
                        if (c.kind == Expr::Kind::kConstant && (c.constant_val & mask) == 1ULL
                            && v.kind == Expr::Kind::kShr && v.constant_val >= 1 && HasVariable(v))
                        {
                            if (ContainsComparison(*v.children[0])
                                && (v.constant_val + 1 < bw
                                    || !HasVariableOutsideComparison(*v.children[0])))
                            {
                                return false;
                            }
                            return true;
                        }
                    }
                }
                return false;
            }

            // Expose bit-exact 0/1 shift conditions hidden under constant bitmasks before
            // condition collection:
            //  1. `(lshr x, k) | ~1` depends only on bit 0 of `lshr x, k` ->
            //     `((lshr x, k) & 1) | ~1`.
            //  2. `(((lshr x, s) ^ 2^tz) - 2^tz) & M` (the lowering of `(ashr x, s) & M`)
            //     when `(M & (2^tz - 1)) == 0` and `SignificantBits(x) <= s + tz + 1`
            //     annihilates all low `tz` shifted bits -> `(-(lshr x, s + tz)) & M`.
            // Both identities hold for every input word; Z3 still verifies the final
            // rewrite against the original un-normalized candidate expression.
            std::unique_ptr< Expr > NormalizeBooleanConditions(const Expr &expr, uint32_t bw) {
                const uint64_t mask = Bitmask(bw);
                auto copy           = std::make_unique< Expr >();
                copy->kind          = expr.kind;
                copy->constant_val  = expr.constant_val;
                copy->var_index     = expr.var_index;
                copy->children.reserve(expr.children.size());
                for (const auto &child : expr.children) {
                    copy->children.push_back(NormalizeBooleanConditions(*child, bw));
                }

                // Identity 1: `kOr(kShr(x, k), ~1)` -> `kOr(kAnd(kShr(x, k), 1), ~1)`.
                if (copy->kind == Expr::Kind::kOr && copy->children.size() == 2) {
                    const uint64_t all_but_lsb = (~uint64_t{ 1 }) & mask;
                    for (size_t side = 0; side < 2; ++side) {
                        const Expr &c = *copy->children[side];
                        const Expr &v = *copy->children[1 - side];
                        if (c.kind == Expr::Kind::kConstant && (c.constant_val & mask) == all_but_lsb
                            && v.kind == Expr::Kind::kShr && v.constant_val >= 1 && HasVariable(v)
                            && SignificantBits(v, bw) > 1)
                        {
                            copy->children[1 - side] =
                                Expr::BitwiseAnd(std::move(copy->children[1 - side]), Expr::Constant(1));
                            return copy;
                        }
                    }
                }

                // Identity 2: masked `ashr(x, s)` whose mask clears all `tz` low shifted bits.
                if (copy->kind == Expr::Kind::kAnd && copy->children.size() == 2) {
                    const Expr *const_node = nullptr;
                    const Expr *val_node   = nullptr;
                    for (size_t side = 0; side < 2; ++side) {
                        if (copy->children[side]->kind == Expr::Kind::kConstant) {
                            const_node = copy->children[side].get();
                            val_node   = copy->children[1 - side].get();
                            break;
                        }
                    }
                    if (const_node != nullptr && val_node != nullptr) {
                        uint64_t eff_mask = const_node->constant_val & mask;
                        // Identity 3: single-bit shifted extraction `(x >> s) & (1 << b)`
                        // (`b > 0`, `s + b < bw`) equals `(1 << b) * ((x >> (s + b)) & 1)`,
                        // exposing the extracted bit as a 0/1 condition for SMT merging.
                        if (eff_mask > 1 && std::has_single_bit(eff_mask)
                            && val_node->kind == Expr::Kind::kShr && val_node->children.size() == 1
                            && HasVariable(*val_node) && !ContainsComparison(*val_node))
                        {
                            const uint32_t b = static_cast< uint32_t >(std::countr_zero(eff_mask));
                            const uint64_t total_shift = val_node->constant_val + b;
                            if (total_shift < bw) {
                                auto shifted =
                                    Expr::LogicalShr(CloneExpr(*val_node->children[0]), total_shift);
                                std::unique_ptr< Expr > bit_cond =
                                    (SignificantBits(*val_node->children[0], bw) <= total_shift + 1)
                                    ? std::move(shifted)
                                    : Expr::BitwiseAnd(std::move(shifted), Expr::Constant(1));
                                return Expr::Mul(Expr::Constant(eff_mask), std::move(bit_cond));
                            }
                        }
                        // Peel an inner width mask `And(inner, width_mask)` emitted by narrow ops.
                        const Expr *inner = val_node;
                        if (inner->kind == Expr::Kind::kAnd && inner->children.size() == 2) {
                            if (inner->children[0]->kind == Expr::Kind::kConstant) {
                                eff_mask &= (inner->children[0]->constant_val & mask);
                                inner = inner->children[1].get();
                            } else if (inner->children[1]->kind == Expr::Kind::kConstant) {
                                eff_mask &= (inner->children[1]->constant_val & mask);
                                inner = inner->children[0].get();
                            }
                        }
                        if (inner->kind == Expr::Kind::kAdd && inner->children.size() == 2) {
                            const Expr *add_c = nullptr;
                            const Expr *xor_n = nullptr;
                            for (size_t s = 0; s < 2; ++s) {
                                if (inner->children[s]->kind == Expr::Kind::kConstant
                                    && inner->children[1 - s]->kind == Expr::Kind::kXor)
                                {
                                    add_c = inner->children[s].get();
                                    xor_n = inner->children[1 - s].get();
                                    break;
                                }
                            }
                            if (add_c != nullptr && xor_n != nullptr && xor_n->children.size() == 2) {
                                const Expr *xor_c = nullptr;
                                const Expr *shr_n = nullptr;
                                for (size_t s = 0; s < 2; ++s) {
                                    if (xor_n->children[s]->kind == Expr::Kind::kConstant
                                        && xor_n->children[1 - s]->kind == Expr::Kind::kShr)
                                    {
                                        xor_c = xor_n->children[s].get();
                                        shr_n = xor_n->children[1 - s].get();
                                        break;
                                    }
                                }
                                if (xor_c != nullptr && shr_n != nullptr && HasVariable(*shr_n)) {
                                    const uint64_t sign = xor_c->constant_val & mask;
                                    const uint64_t neg_sign = (~sign + 1) & mask;
                                    if (sign >= 2 && (sign & (sign - 1)) == 0
                                        && (add_c->constant_val & mask) == neg_sign
                                        && (eff_mask & (sign - 1)) == 0)
                                    {
                                        const uint32_t tz = static_cast< uint32_t >(std::countr_zero(sign));
                                        const uint64_t top_shift = shr_n->constant_val + tz;
                                        if (top_shift < bw
                                            && SignificantBits(*shr_n->children[0], bw) <= top_shift + 1)
                                        {
                                            auto sign_bit = Expr::LogicalShr(
                                                CloneExpr(*shr_n->children[0]), top_shift
                                            );
                                            return Expr::BitwiseAnd(
                                                Expr::Negate(std::move(sign_bit)),
                                                Expr::Constant(eff_mask)
                                            );
                                        }
                                    }
                                }
                            }
                        }
                    }
                }

                return copy;
            }

            void CollectComparisonConstants(const Expr &expr, uint32_t bw, std::vector< uint64_t > &out) {
                if (IsComparison(expr.kind) && expr.children.size() == 2) {
                    const uint64_t mask = Bitmask(bw);
                    for (const auto &ch : expr.children) {
                        if (ch->kind == Expr::Kind::kConstant) {
                            const uint64_t c = ch->constant_val & mask;
                            for (const uint64_t v : { c, (c - 1) & mask, (c + 1) & mask }) {
                                if (out.size() < 24 && !llvm::is_contained(out, v)) {
                                    out.push_back(v);
                                }
                            }
                        }
                    }
                }
                for (const auto &ch : expr.children) {
                    CollectComparisonConstants(*ch, bw, out);
                }
            }

            // The outermost conditions of `expr`, each structurally distinct one
            // once, and where each occurrence stands.
            void CollectConditions(
                const Expr &expr, uint32_t bw, std::vector< const Expr * > &conditions,
                std::unordered_map< const Expr *, uint32_t > &slot_of
            ) {
                if (IsCondition(expr, bw)) {
                    for (uint32_t slot = 0; slot < conditions.size(); ++slot) {
                        if (ExprStructurallyEqual(*conditions[slot], expr)) {
                            slot_of[&expr] = slot;
                            return;
                        }
                    }
                    slot_of[&expr] = static_cast< uint32_t >(conditions.size());
                    conditions.push_back(&expr);
                    return;
                }
                for (const auto &child : expr.children) {
                    CollectConditions(*child, bw, conditions, slot_of);
                }
            }

            // `expr` with each condition read as the variable of its class: the
            // variable masked to its one bit, negated where the condition is the
            // class's negation.
            std::unique_ptr< Expr > Abstract(
                const Expr &expr, const std::unordered_map< const Expr *, uint32_t > &slot_of,
                const std::vector< uint32_t > &representative, const std::vector< bool > &negated,
                uint32_t first_condition
            ) {
                if (const auto found = slot_of.find(&expr); found != slot_of.end()) {
                    const uint32_t slot = found->second;
                    auto variable       = Expr::BitwiseAnd(
                        Expr::Variable(first_condition + representative[slot]), Expr::Constant(1)
                    );
                    if (negated[slot]) {
                        return Expr::BitwiseXor(std::move(variable), Expr::Constant(1));
                    }
                    return variable;
                }
                auto copy = std::make_unique< Expr >();
                copy->kind         = expr.kind;
                copy->constant_val = expr.constant_val;
                copy->var_index    = expr.var_index;
                for (const auto &child : expr.children) {
                    copy->children.push_back(
                        Abstract(*child, slot_of, representative, negated, first_condition)
                    );
                }
                return copy;
            }

            void UsedVariables(const Expr &expr, std::vector< bool > &used) {
                if (expr.kind == Expr::Kind::kVariable) {
                    used.at(expr.var_index) = true;
                    return;
                }
                for (const auto &child : expr.children) {
                    UsedVariables(*child, used);
                }
            }

            // `expr` with variable `v` replaced by `meaning[v]`.
            std::unique_ptr< Expr > Substitute(
                const Expr &expr, const std::vector< std::unique_ptr< Expr > > &meaning
            ) {
                if (expr.kind == Expr::Kind::kVariable) {
                    return CloneExpr(*meaning.at(expr.var_index));
                }
                auto copy = std::make_unique< Expr >();
                copy->kind         = expr.kind;
                copy->constant_val = expr.constant_val;
                copy->var_index    = expr.var_index;
                for (const auto &child : expr.children) {
                    copy->children.push_back(Substitute(*child, meaning));
                }
                return copy;
            }

            bool IsConstant(const Expr &expr, uint64_t value, uint32_t bw) {
                return expr.kind == Expr::Kind::kConstant
                    && (expr.constant_val & Bitmask(bw)) == (value & Bitmask(bw));
            }

            // `expr` without the identities the IR does not spell: `0 + x`,
            // `x ^ 0`, `x | 0`, `1 * x`, `-1 * x` as `-x`, and a condition masked
            // to the one bit it already is. The rebuild reads an existing
            // instruction only where the rewrite applies the same operator to
            // the same operands (`IrReuse`), so a condition put back as
            // `y | (0 + -y)` would be built again beside the `y | -y` the
            // function holds.
            std::unique_ptr< Expr > Tidy(std::unique_ptr< Expr > expr, uint32_t bw) {
                for (auto &child : expr->children) {
                    child = Tidy(std::move(child), bw);
                }
                const auto take = [&](size_t index) { return std::move(expr->children[index]); };
                switch (expr->kind) {
                    case Expr::Kind::kAdd:
                    case Expr::Kind::kOr:
                    case Expr::Kind::kXor:
                        for (size_t side = 0; side < 2; ++side) {
                            if (IsConstant(*expr->children[side], 0, bw)) {
                                return take(1 - side);
                            }
                        }
                        break;
                    case Expr::Kind::kMul:
                        for (size_t side = 0; side < 2; ++side) {
                            if (IsConstant(*expr->children[side], 1, bw)) {
                                return take(1 - side);
                            }
                            if (IsConstant(*expr->children[side], ~uint64_t{ 0 }, bw)) {
                                return Expr::Negate(take(1 - side));
                            }
                        }
                        break;
                    case Expr::Kind::kAnd:
                        for (size_t side = 0; side < 2; ++side) {
                            if (IsConstant(*expr->children[side], 1, bw)
                                && SignificantBits(*expr->children[1 - side], bw) <= 1)
                            {
                                return take(1 - side);
                            }
                        }
                        break;
                    default:
                        break;
                }
                return expr;
            }

            // A function of conditions alone, from its values on the `2^k`
            // assignments of them (`sig`, variable `v` at bit `v`): the sum over
            // the sets of conditions of a coefficient times their conjunction,
            // the coefficients being the Moebius transform of the values. Exact
            // on every assignment of 0s and 1s, which is every value conditions
            // take - so there is nothing to search for.
            std::unique_ptr< Expr > MultilinearForm(
                const std::vector< uint64_t > &sig, uint32_t variables, uint32_t bw
            ) {
                const uint64_t mask = Bitmask(bw);
                std::vector< uint64_t > coefficient(sig.begin(), sig.end());
                for (uint32_t variable = 0; variable < variables; ++variable) {
                    for (size_t set = 0; set < coefficient.size(); ++set) {
                        if ((set >> variable) & 1) {
                            coefficient[set] =
                                (coefficient[set] - coefficient[set ^ (size_t{ 1 } << variable)]) & mask;
                        }
                    }
                }
                std::unique_ptr< Expr > sum;
                for (size_t set = 0; set < coefficient.size(); ++set) {
                    if (coefficient[set] == 0) {
                        continue;
                    }
                    std::unique_ptr< Expr > term;
                    for (uint32_t variable = 0; variable < variables; ++variable) {
                        if ((set >> variable) & 1) {
                            auto factor = Expr::Variable(variable);
                            term = term == nullptr ? std::move(factor)
                                                   : Expr::BitwiseAnd(std::move(term), std::move(factor));
                        }
                    }
                    term = term == nullptr ? Expr::Constant(coefficient[set])
                                           : Expr::Mul(Expr::Constant(coefficient[set]), std::move(term));
                    sum = sum == nullptr ? std::move(term) : Expr::Add(std::move(sum), std::move(term));
                }
                return Tidy(sum == nullptr ? Expr::Constant(0) : std::move(sum), bw);
            }

        } // namespace boolean_reading

        // Whether `cand` holds as a leaf a comparison, or a `select` on one: a
        // narrow comparison the exact reading takes in where this collection
        // did not (`ExactNarrowReadingMbaCandidate`).
        bool HoldsComparisonLeaf(const MBACandidate &cand) {
            return llvm::any_of(cand.leaf_values, [](const llvm::Value *leaf) {
                if (const auto *select = llvm::dyn_cast< llvm::SelectInst >(leaf)) {
                    return llvm::isa< llvm::ICmpInst >(select->getCondition());
                }
                return llvm::isa< llvm::ICmpInst >(leaf);
            });
        }

        // Whether the boolean reading has anything to read in `cand`: a
        // condition in its tree, or a comparison it reads as a leaf, which the
        // boolean cut takes in.
        bool ReadsConditions(const MBACandidate &cand) {
            if (llvm::any_of(cand.leaf_values, [](const llvm::Value *leaf) {
                    return llvm::isa< llvm::ICmpInst >(leaf);
                }))
            {
                return true;
            }
            if (cand.expr == nullptr) {
                return false;
            }
            auto normalized = boolean_reading::NormalizeBooleanConditions(*cand.expr, cand.bitwidth);
            std::vector< const Expr * > conditions;
            std::unordered_map< const Expr *, uint32_t > slot_of;
            boolean_reading::CollectConditions(*normalized, cand.bitwidth, conditions, slot_of);
            return !conditions.empty();
        }

        // Search for a rewrite of `cand` with its conditions read as variables
        // (`CobraPassOptions::boolean_variables`): the search the boolean cut of a
        // root the ordinary one turned down is given (`BooleanCutMbaCandidate`).
        //
        // A comparison, and the sign bit of a value, is 0 or 1 on every input,
        // and replacing it with a variable masked to one bit changes nothing the
        // tree computes - only what the search is shown. Over the words, "is any
        // bit of `x` set" is not a function of the bits of `x` one at a time,
        // and a shift by `w - 1` does not mean the same at the narrower widths
        // the search solves in; over a 0/1 variable, `fshl(-c, b, 1)` with the
        // sign of `b` being `c` is `-c`.
        //
        // Two conditions are one variable only where the solver proves them the
        // same, or one the negation of the other, over the tree's variables; the
        // probes only choose which pairs it is asked about, and an undecided
        // answer leaves the two apart. The rewrite is then put back in terms of
        // the conditions it read, and `VerifyCandidate` proves it against the
        // tree with the solver alone - the reading and the merges included.
        OutcomeCache::Entry ProposeBooleanRewrite(
            const MBACandidate &cand, const CobraPassOptions &options, CobraStatistics &stats
        ) {
            using namespace boolean_reading;
            if (cand.expr == nullptr || !options.z3_verify) {
                return nullptr;
            }
            const uint32_t bw   = cand.bitwidth;
            const auto base     = static_cast< uint32_t >(cand.var_names.size());
            auto normalized     = NormalizeBooleanConditions(*cand.expr, bw);
            std::vector< const Expr * > conditions;
            std::unordered_map< const Expr *, uint32_t > slot_of;
            CollectConditions(*normalized, bw, conditions, slot_of);
            // Each condition is a variable the search has to sweep, and a pair is
            // a question to the solver: past a handful there is neither.
            constexpr size_t kMaxConditions = 8;
            if (conditions.empty() || conditions.size() > kMaxConditions) {
                return nullptr;
            }
            ++stats.boolean_trees;
            stats.boolean_conditions += conditions.size();

            // The same inputs for every condition, so that two are compared on
            // the values they take together: random words, boundary values, and
            // comparison constants (c, c-1, c+1) that comparisons turn on.
            constexpr int kProbes = 96;
            static const uint64_t kBoundary[] = { 0, 1, 2, ~uint64_t{ 0 }, ~uint64_t{ 0 } - 1,
                                                  uint64_t{ 1 } << 63, (uint64_t{ 1 } << 63) - 1 };
            std::vector< uint64_t > interesting;
            interesting.reserve(32);
            for (const uint64_t b : kBoundary) {
                const uint64_t m = b & Bitmask(bw);
                if (!llvm::is_contained(interesting, m)) {
                    interesting.push_back(m);
                }
            }
            for (const Expr *cond : conditions) {
                CollectComparisonConstants(*cond, bw, interesting);
            }
            uint64_t state  = 0x9E3779B97F4A7C15ULL ^ cand.fingerprint.structure;
            const auto next = [&] {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                return state;
            };
            std::vector< std::vector< uint64_t > > probes(kProbes, std::vector< uint64_t >(base));
            for (size_t round = 0; round < static_cast< size_t >(kProbes); ++round) {
                if (round < interesting.size()) {
                    for (auto &value : probes[round]) {
                        value = interesting[round];
                    }
                } else {
                    for (auto &value : probes[round]) {
                        value = (round < interesting.size() + 16
                                     ? interesting[next() % interesting.size()]
                                     : next())
                            & Bitmask(bw);
                    }
                }
            }
            std::vector< std::vector< uint64_t > > seen(conditions.size());
            for (size_t slot = 0; slot < conditions.size(); ++slot) {
                for (const auto &values : probes) {
                    const uint64_t value = EvalExpr(*conditions[slot], values, bw);
                    if (value > 1) {
                        // Not a condition after all; nothing is read as one.
                        RejectReason() = "boolean reading: a condition evaluated to " + std::to_string(value);
                        return nullptr;
                    }
                    seen[slot].push_back(value);
                }
            }

            std::vector< uint32_t > representative(conditions.size());
            std::vector< bool > negated(conditions.size(), false);
            for (uint32_t slot = 0; slot < conditions.size(); ++slot) {
                representative[slot] = slot;
                for (uint32_t other = 0; other < slot; ++other) {
                    if (representative[other] != other) {
                        continue;
                    }
                    const bool same     = seen[slot] == seen[other];
                    const bool opposite = !same && llvm::all_of(llvm::seq< size_t >(0, kProbes), [&](size_t k) {
                        return seen[slot][k] == (seen[other][k] ^ 1);
                    });
                    if (!same && !opposite) {
                        continue;
                    }
                    auto claim = CloneExpr(*conditions[other]);
                    if (opposite) {
                        claim = Expr::BitwiseXor(std::move(claim), Expr::Constant(1));
                    }
                    // Speculative condition merging is purely an optimization hint: try the
                    // zero-cost ring normalizer first, cap the solver timeout so hard raw-flag
                    // pairs never burn 1,000 ms each, and never mark the candidate `RestedOnUnknown`
                    // (which would prevent OutcomeCache insertion and re-trigger timeouts every run).
                    if (ProveEqualByRingNormalForm(*conditions[slot], *claim, bw)) {
                        ++stats.boolean_merged;
                        representative[slot] = other;
                        negated[slot]        = opposite;
                        break;
                    }
                    auto settings = options.z3_settings;
                    settings.unknown_result_mode = Z3UnknownResultMode::kFail;
                    settings.timeout_ms          = std::min< uint32_t >(settings.timeout_ms, 25u);
                    const auto proof =
                        VerifyExprsWithStrategy(*conditions[slot], *claim, cand.var_names, bw, settings);
                    ++stats.solver_calls;
                    if (proof.unknown) {
                        ++stats.boolean_undecided;
                        continue;
                    }
                    if (proof.equivalent) {
                        ++stats.boolean_merged;
                        representative[slot] = other;
                        negated[slot]        = opposite;
                        break;
                    }
                }
            }

            // Choose the cheapest condition in each merged equivalence class
            // (preferring an explicit comparison over a multi-instruction bit-hack,
            // then smallest AST node count) so the rewrite uses the cheapest IR
            // condition regardless of operand traversal order.
            const auto cond_rank = [&](uint32_t idx) {
                return std::make_pair(
                    IsComparison(conditions[idx]->kind) ? 0u : 1u, CountNodes(*conditions[idx])
                );
            };
            std::vector< uint32_t > best_of(conditions.size());
            for (uint32_t i = 0; i < conditions.size(); ++i) {
                best_of[i] = i;
            }
            for (uint32_t slot = 0; slot < conditions.size(); ++slot) {
                const uint32_t root = representative[slot];
                if (cond_rank(slot) < cond_rank(best_of[root])) {
                    best_of[root] = slot;
                }
            }
            std::vector< uint32_t > final_rep(conditions.size());
            std::vector< bool > final_neg(conditions.size(), false);
            for (uint32_t slot = 0; slot < conditions.size(); ++slot) {
                const uint32_t root = representative[slot];
                const uint32_t best = best_of[root];
                final_rep[slot]     = best;
                final_neg[slot]     = (negated[slot] != negated[best]);
            }
            representative = std::move(final_rep);
            negated        = std::move(final_neg);

            // The tree over its variables and one per class of conditions, then
            // only the variables it still reads, in that order.
            auto abstracted = Abstract(*normalized, slot_of, representative, negated, base);
            std::vector< bool > used(base + conditions.size(), false);
            UsedVariables(*abstracted, used);
            std::vector< uint32_t > compact(used.size(), 0);
            std::vector< std::string > names;
            std::vector< std::unique_ptr< Expr > > meaning;
            bool only_conditions = true;
            llvm::StringSet<> taken;
            for (const auto &name : cand.var_names) {
                taken.insert(name);
            }
            for (uint32_t variable = 0; variable < used.size(); ++variable) {
                if (!used[variable]) {
                    continue;
                }
                compact[variable] = static_cast< uint32_t >(names.size());
                if (variable < base) {
                    names.push_back(cand.var_names[variable]);
                    meaning.push_back(Expr::Variable(variable));
                    only_conditions = false;
                    continue;
                }
                std::string name = "cond" + std::to_string(variable - base);
                while (!taken.insert(name).second) {
                    name += "'";
                }
                names.push_back(std::move(name));
                meaning.push_back(Tidy(CloneExpr(*conditions[variable - base]), bw));
            }
            RemapVarIndices(*abstracted, compact);
            const auto variables = static_cast< uint32_t >(names.size());
            if (variables > options.max_vars || variables > 20) {
                RejectReason() = "boolean reading: more variables than max_vars";
                return nullptr;
            }

            Options opts{ .bitwidth         = bw,
                          .max_vars         = options.max_vars,
                          .spot_check       = true,
                          .enabled_families = options.enabled_families,
                          .evaluator        = Evaluator::FromExpr(*abstracted, bw),
                          .demanded_mask    = cand.demanded_mask,
                          .read_shifted_operand = true };
            const auto sig = EvaluateBooleanSignature(*abstracted, variables, bw);
            // A tree that reads nothing but conditions is its table of values;
            // one that reads words as well goes to the search.
            Result< SimplifyOutcome > result = only_conditions
                ? Result< SimplifyOutcome >(Ok(SimplifyOutcome{
                      .kind = SimplifyOutcome::Kind::kSimplified,
                      .expr = MultilinearForm(sig, variables, bw) }))
                : Simplify(sig, names, abstracted.get(), opts);
            // `COBRA_BOOLEAN_DEBUG=1`: the tree as the search was given it, and what came of it.
            static const bool debug = std::getenv("COBRA_BOOLEAN_DEBUG") != nullptr;
            if (debug) {
                llvm::errs() << "cobra: boolean reading of " << RenderSSA(*cand.expr, cand.var_names) << "\n  "
                             << conditions.size() << " condition(s), read as "
                             << RenderSSA(*abstracted, names) << "\n  -> "
                             << (result.has_value() && result.value().kind == SimplifyOutcome::Kind::kSimplified
                                     ? RenderSSA(*result.value().expr, result.value().real_vars.empty() ? names : result.value().real_vars)
                                     : std::string("not simplified: ")
                                           + (result.has_value() ? result.value().diag.reason : result.error().message))
                             << "\n";
                for (uint32_t slot = 0; slot < conditions.size(); ++slot) {
                    llvm::errs() << "  condition " << slot << ": " << RenderSSA(*conditions[slot], cand.var_names)
                                 << (representative[slot] != slot
                                         ? std::string(" = ") + (negated[slot] ? "not " : "") + "condition "
                                               + std::to_string(representative[slot])
                                         : std::string())
                                 << "\n";
                }
            }
            if (!result.has_value() || result.value().kind != SimplifyOutcome::Kind::kSimplified) {
                RejectReason() = "boolean reading (" + std::to_string(conditions.size())
                    + " condition(s)): not simplified"
                    + (result.has_value() ? ": " + result.value().diag.reason : std::string());
                return nullptr;
            }
            auto rewrite = std::move(result.value().expr);
            if (!result.value().real_vars.empty()) {
                auto support = TryBuildVarSupport(names, result.value().real_vars);
                if (!support.has_value()) {
                    RejectReason() = "boolean reading: the rewrite names a variable it was not given";
                    return nullptr;
                }
                RemapVarIndices(*rewrite, *support);
            }
            // Back in terms of the tree's own variables: what `VerifyCandidate`
            // proves, and what the IR is rebuilt from.
            auto restored = Tidy(Substitute(*rewrite, meaning), bw);
            if (std::getenv("COBRA_BOOLEAN_DEBUG") != nullptr) {
                llvm::errs() << "  restored " << RenderSSA(*restored, cand.var_names) << "\n";
            }
            if (!IsBetter(ComputeCost(*restored).cost, ComputeCost(*cand.expr).cost)) {
                RejectReason() = "boolean reading: not cheaper: " + RenderSSA(*restored, cand.var_names);
                return nullptr;
            }
            ++stats.boolean_found;
            return std::make_shared< const CandidateOutcome >(CandidateOutcome{
                .expr               = std::move(restored),
                .real_vars          = {},
                .real_var_positions = {},
                .accepted_unknown   = false,
                .verified           = false,
                .boolean_reading    = true });
        }
#endif

        // Search for a rewrite of one candidate and put it through the cost
        // gate. Returns null when either rejects it, and otherwise a rewrite that
        // still has to be verified (`VerifyCandidate`).
        OutcomeCache::Entry ProposeOrdinaryRewrite(
            const MBACandidate &cand, const CobraPassOptions &options, SolveVerdict &verdict,
            CobraStatistics &stats
        ) {
            const auto since = [](std::chrono::steady_clock::time_point begin) {
                return static_cast< uint64_t >(
                    std::chrono::duration_cast< std::chrono::nanoseconds >(
                        std::chrono::steady_clock::now() - begin
                    )
                        .count()
                );
            };
            verdict = SolveVerdict::kUnsolved;
            RejectReason().clear();
            Options opts{ .bitwidth         = cand.bitwidth,
                          .max_vars         = options.max_vars,
                          .spot_check       = true,
                          .enabled_families = options.enabled_families,
                          .evaluator        = cand.evaluator,
                          .demanded_mask    = cand.demanded_mask,
                          .read_shifted_operand = true };

            // Pass AST when available — unlocks semilinear,
            // MixedRewrite, and decomposition pipelines.
            const Expr *ast = cand.expr.get();

            // A comparison is true on a vanishing fraction of its inputs - an
            // equality of two words on one in 2^64 - so no probe, Boolean or
            // random, will ever see both sides of it, and a result fitted to
            // the probes is a guess about the side they missed. With the
            // narrow-width reading of trees such chains reach the values they
            // compare, and the guess folds a loop's exit test to a constant.
            // Only a proof can accept such a rewrite, so without one the
            // candidate is declined.
            if (!options.z3_verify
                && (cand.holds_comparison || (ast != nullptr && ContainsComparison(*ast))))
            {
                ++NumSkippedUnsupported;
                RejectReason() = "a comparison needs solver verification";
                LLVM_DEBUG(
                    llvm::dbgs() << "CoBRA: skipping — a comparison needs solver verification\n"
                );
                return nullptr;
            }

            const auto search_begin = std::chrono::steady_clock::now();
            const auto &sig         = EnsureSignature(cand);
            auto result             = Simplify(sig, cand.var_names, ast, opts);
            const uint64_t searching = since(search_begin);


            stats.search_nanoseconds += searching;
            if (result.has_value() && result.value().kind == SimplifyOutcome::Kind::kSimplified) {
                ++stats.search_found;
                stats.search_found_nanoseconds += searching;
            }

            // A tree that computes one of its own inputs. Obfuscated identity
            // updates - `x` rewritten through a borrow, a shift and an add chain
            // that cancel - are such trees, and once a comparison stands in for
            // the borrow no technique of the search above reads them. Random
            // full-width inputs say which input it is; the proof decides, so this
            // is only offered when the sweep makes such proofs affordable.
            //
            // The leaf is phrased the way the tree reads it (`LeafExpr`), not as
            // a bare variable. Where a leaf is narrower than the tree every
            // reading of the tree masks it to its own width, so a bare variable
            // is a different function and the probe below fails on an identity
            // that holds. That hid the whole family wherever the value an
            // obfuscator rebuilt had been read at a narrower width than the
            // arithmetic above it - a 32-bit read summed into a 64-bit address,
            // say - which is most of where this shape is written.
            const bool searched = result.has_value() && result.value().kind == SimplifyOutcome::Kind::kSimplified;
            if (!searched && options.z3_verify
                && (options.z3_settings.sweep || cand.tree_size <= 24) && ast != nullptr)
            {
                const auto count = static_cast< uint32_t >(cand.var_names.size());
                for (uint32_t index = 0; index < count; ++index) {
                    auto leaf = LeafExpr(cand, index);
                    if (leaf == nullptr) {
                        continue;
                    }
                    if (FullWidthCheckEval(cand.evaluator, count, *leaf, cand.bitwidth, 32).passed) {
                        ++stats.leaf_identities;
                        verdict = SolveVerdict::kSolved;
                        return std::make_shared< const CandidateOutcome >(CandidateOutcome{
                            .expr               = std::move(leaf),
                            .real_vars          = {},
                            .real_var_positions = {},
                            .accepted_unknown   = false,
                            .verified           = false });
                    }
                }
            }
            if (!result.has_value()) {
                ++NumSkippedUnsupported;
                RejectReason() = "error: " + result.error().message;
                LLVM_DEBUG(
                    llvm::dbgs() << "CoBRA: skipping candidate: " << result.error().message
                                 << "\n"
                );
                return nullptr;
            }

            if (result.value().kind != SimplifyOutcome::Kind::kSimplified) {
                ++NumSkippedUnsupported;
                RejectReason() = "not simplified: " + result.value().diag.reason;
                LLVM_DEBUG(
                    llvm::dbgs() << "CoBRA: not simplified: " << result.value().diag.reason
                                 << "\n"
                );
                return nullptr;
            }

            // Cost gate: don't replace if simplified form is not
            // smaller. nuw/nsw flags are intentionally dropped —
            // CoBRA's Expr model is modular arithmetic and we
            // cannot soundly preserve wrapping guarantees.
            //
            // Runs before verification: it is a purely syntactic comparison of
            // the two forms, so a candidate it rejects is rejected whatever the
            // solver would have said, and checking it first keeps the rejected
            // majority out of the solver entirely.
            if (cand.expr != nullptr) {
                auto original_cost   = ComputeCost(*cand.expr);
                auto simplified_cost = ComputeCost(*result.value().expr);
                if (!IsBetter(simplified_cost.cost, original_cost.cost)) {
                    verdict = SolveVerdict::kNotCheaper;
                    ++NumSkippedCost;
                    RejectReason() = "not cheaper: " + RenderSSA(*result.value().expr, cand.var_names);
                    LLVM_DEBUG(
                        llvm::dbgs() << "CoBRA: skipping — simplified form is not smaller\n"
                    );
                    return nullptr;
                }
            }

            // Resolved against the candidate the rewrite was found for, while its
            // names still mean what the solve meant by them.
            std::vector< uint32_t > positions;
            if (!result.value().real_vars.empty()) {
                auto support = TryBuildVarSupport(cand.var_names, result.value().real_vars);
                if (!support.has_value()) {
                    ++NumSkippedUnsupported;
                    {
                        std::string names;
                        for (const auto &n : result.value().real_vars) { names += n + " "; }
                        std::string have;
                        for (const auto &n : cand.var_names) { have += n + " "; }
                        RejectReason() = "real_vars {" + names + "} not within {" + have + "}";
                    }
                    LLVM_DEBUG(
                        llvm::dbgs() << "CoBRA: skipping — real_vars not contained in "
                                        "candidate variable set\n"
                    );
                    return nullptr;
                }
                positions = std::move(*support);
            }

            verdict = SolveVerdict::kSolved;
            return std::make_shared< const CandidateOutcome >(CandidateOutcome{
                .expr               = std::move(result.value().expr),
                .real_vars          = std::move(result.value().real_vars),
                .real_var_positions = std::move(positions),
                .accepted_unknown   = false,
                .verified           = false });
        }

        namespace free_leaf_reading {

            // The variable `expr` is, read through the mask of `meaning`, when
            // it is one of the freed leaves; and `count` otherwise.
            uint32_t FreedLeaf(
                const Expr &expr, const std::vector< std::unique_ptr< Expr > > &meaning,
                const std::vector< bool > &freed
            ) {
                if (expr.kind != Expr::Kind::kAnd && expr.kind != Expr::Kind::kOr) {
                    return static_cast< uint32_t >(meaning.size());
                }
                for (uint32_t variable = 0; variable < meaning.size(); ++variable) {
                    if (freed[variable] && ExprStructurallyEqual(expr, *meaning[variable])) {
                        return variable;
                    }
                }
                return static_cast< uint32_t >(meaning.size());
            }

            // Which of the `freed` variables `expr` reads outside their masks.
            void MarkBare(
                const Expr &expr, const std::vector< std::unique_ptr< Expr > > &meaning,
                const std::vector< bool > &freed, std::vector< bool > &bare
            ) {
                if (FreedLeaf(expr, meaning, freed) < meaning.size()) {
                    return;
                }
                if (expr.kind == Expr::Kind::kVariable) {
                    if (expr.var_index < bare.size()) {
                        bare[expr.var_index] = true;
                    }
                    return;
                }
                for (const auto &child : expr.children) {
                    MarkBare(*child, meaning, freed, bare);
                }
            }

            // `expr` with every freed leaf's mask taken off.
            std::unique_ptr< Expr > Free(
                const Expr &expr, const std::vector< std::unique_ptr< Expr > > &meaning,
                const std::vector< bool > &freed
            ) {
                if (const uint32_t variable = FreedLeaf(expr, meaning, freed); variable < meaning.size()) {
                    return Expr::Variable(variable);
                }
                auto copy = std::make_unique< Expr >();
                copy->kind         = expr.kind;
                copy->constant_val = expr.constant_val;
                copy->var_index    = expr.var_index;
                for (const auto &child : expr.children) {
                    copy->children.push_back(Free(*child, meaning, freed));
                }
                return copy;
            }

            // `expr` with every freed variable read through its mask again.
            std::unique_ptr< Expr > Mask(
                const Expr &expr, const std::vector< std::unique_ptr< Expr > > &meaning,
                const std::vector< bool > &freed
            ) {
                if (expr.kind == Expr::Kind::kVariable && expr.var_index < freed.size()
                    && freed[expr.var_index])
                {
                    return CloneExpr(*meaning[expr.var_index]);
                }
                auto copy = std::make_unique< Expr >();
                copy->kind         = expr.kind;
                copy->constant_val = expr.constant_val;
                copy->var_index    = expr.var_index;
                for (const auto &child : expr.children) {
                    copy->children.push_back(Mask(*child, meaning, freed));
                }
                return copy;
            }

        } // namespace free_leaf_reading

        // A tree the search turned down, read again with its masked leaves free.
        //
        // A leaf narrower than the tree, or one with bits known, is read through
        // a mask (`LeafExpr`): a 32-bit read summed into a 64-bit word is
        // `v & 0xffffffff` wherever the tree reads it. The search takes that mask
        // for an operator applied to a variable, and an identity of the masked
        // value can then be one no technique of it reads: a base plus an offset
        // spelled `((a + b | 1) - (a ^ b) & -2) + (a ^ b)` is `a + b`, found at
        // once with `b` free and not at all with `b` a 32-bit read.
        //
        // A rewrite that holds for every value of a variable holds for the values
        // its mask lets through, so each leaf the tree reads only through its
        // mask is made a free variable, the search is asked again, and its answer
        // is read back with the mask around each such variable - the tree's own
        // function, which `VerifyCandidate` then checks as it checks any rewrite.
        // A leaf also read bare somewhere keeps its mask: freeing it in one place
        // and not the other would hand the search another function.
        OutcomeCache::Entry ProposeFreeLeafRewrite(
            const MBACandidate &cand, const CobraPassOptions &options, CobraStatistics &stats
        ) {
            using namespace free_leaf_reading;
            if (cand.expr == nullptr) {
                return nullptr;
            }
            const uint32_t bw    = cand.bitwidth;
            const auto variables = static_cast< uint32_t >(cand.var_names.size());
            std::vector< std::unique_ptr< Expr > > meaning;
            std::vector< bool > freed(variables, false);
            for (uint32_t variable = 0; variable < variables; ++variable) {
                auto leaf       = LeafExpr(cand, variable);
                freed[variable] = leaf != nullptr && leaf->kind != Expr::Kind::kVariable;
                meaning.push_back(freed[variable] ? std::move(leaf) : Expr::Variable(variable));
            }
            std::vector< bool > bare(variables, false);
            MarkBare(*cand.expr, meaning, freed, bare);
            for (uint32_t variable = 0; variable < variables; ++variable) {
                freed[variable] = freed[variable] && !bare[variable];
            }
            if (llvm::none_of(freed, [](bool free) { return free; })) {
                return nullptr;
            }
            auto read = Free(*cand.expr, meaning, freed);
            if (!options.z3_verify && ContainsComparison(*read)) {
                return nullptr;
            }
            ++stats.free_leaf_trees;

            Options opts{ .bitwidth         = bw,
                          .max_vars         = options.max_vars,
                          .spot_check       = true,
                          .enabled_families = options.enabled_families,
                          .evaluator        = Evaluator::FromExpr(*read, bw),
                          .demanded_mask    = cand.demanded_mask,
                          .read_shifted_operand = true };
            const auto sig = EvaluateBooleanSignature(*read, variables, bw);
            auto result    = Simplify(sig, cand.var_names, read.get(), opts);
            if (!result.has_value() || result.value().kind != SimplifyOutcome::Kind::kSimplified) {
                RejectReason() = "free-leaf reading: not simplified"
                    + (result.has_value() ? ": " + result.value().diag.reason : std::string());
                return nullptr;
            }
            auto rewrite = std::move(result.value().expr);
            if (!result.value().real_vars.empty()) {
                auto support = TryBuildVarSupport(cand.var_names, result.value().real_vars);
                if (!support.has_value()) {
                    RejectReason() = "free-leaf reading: the rewrite names a variable it was not given";
                    return nullptr;
                }
                RemapVarIndices(*rewrite, *support);
            }
            auto restored = Mask(*rewrite, meaning, freed);
            if (!IsBetter(ComputeCost(*restored).cost, ComputeCost(*cand.expr).cost)) {
                RejectReason() = "free-leaf reading: not cheaper: " + RenderSSA(*restored, cand.var_names);
                return nullptr;
            }
            ++stats.free_leaf_found;
            return std::make_shared< const CandidateOutcome >(CandidateOutcome{
                .expr               = std::move(restored),
                .real_vars          = {},
                .real_var_positions = {},
                .accepted_unknown   = false,
                .verified           = false });
        }

        // Search for a rewrite of one candidate and put it through the cost gate
        // (`ProposeOrdinaryRewrite`), and with `boolean_variables` read its
        // conditions as variables (`ProposeBooleanRewrite`) - first for a tree that
        // compares, and otherwise where the search finds nothing:
        // on every reading of a root - the full collection, its re-cuts and the
        // cuts that keep a shared value whole, where the operand of a sign bit is a
        // leaf and the rewrite is the shift the function already holds - and alone
        // on the boolean cut, whose narrow comparisons every other search reads as
        // opaque.
        OutcomeCache::Entry ProposeRewriteAsRead(
            const MBACandidate &cand, const CobraPassOptions &options, SolveVerdict &verdict,
            CobraStatistics &stats
        ) {
            if (IsBooleanCutLimit(cand.node_limit)
                && (!cand.comparison_free_only || cand.expr == nullptr
                    || ContainsComparison(*cand.expr)))
            {
                verdict = SolveVerdict::kUnsolved;
                RejectReason().clear();
#ifdef COBRA_HAS_Z3
                if (options.boolean_variables) {
                    auto outcome = ProposeBooleanRewrite(cand, options, stats);
                    if (outcome != nullptr) {
                        verdict = SolveVerdict::kSolved;
                    }
                    return outcome;
                }
#endif
                RejectReason() = "a boolean cut without the boolean reading";
                return nullptr;
            }
#ifdef COBRA_HAS_Z3
            const bool reads_conditions =
                options.boolean_variables && options.z3_verify && cand.expr != nullptr;
            // A tree that compares goes to the reading of its conditions first. The
            // search fits a comparison to probes that almost never land where it
            // turns (`ProposeOrdinaryRewrite` says why), so what it proposes for
            // such a tree is mostly a guess the proof then refutes - and a refuted
            // proposal is the candidate's last word: the reading would never be
            // asked.
            if (reads_conditions && ContainsComparison(*cand.expr)) {
                verdict = SolveVerdict::kUnsolved;
                RejectReason().clear();
                if (auto outcome = ProposeBooleanRewrite(cand, options, stats)) {
                    verdict = SolveVerdict::kSolved;
                    return outcome;
                }
                const std::string reason = RejectReason();
                auto ordinary = ProposeOrdinaryRewrite(cand, options, verdict, stats);
                if (ordinary == nullptr && !reason.empty()) {
                    RejectReason() += "; " + reason;
                }
                return ordinary;
            }
#endif
            auto ordinary = ProposeOrdinaryRewrite(cand, options, verdict, stats);
#ifdef COBRA_HAS_Z3
            if (ordinary == nullptr && reads_conditions) {
                const std::string reason = RejectReason();
                if (auto outcome = ProposeBooleanRewrite(cand, options, stats)) {
                    verdict = SolveVerdict::kSolved;
                    return outcome;
                }
                RejectReason() = reason + (RejectReason().empty() ? "" : "; " + RejectReason());
            }
#endif
            return ordinary;
        }

        namespace keyed_leaf_reading {

            // The variable and the constant of `expr` when it is `v ^ c`, either way
            // round, with `c` not zero.
            std::optional< std::pair< uint32_t, uint64_t > > KeyedLeaf(const Expr &expr, uint32_t bw) {
                if (expr.kind != Expr::Kind::kXor) {
                    return std::nullopt;
                }
                for (size_t side = 0; side < 2; ++side) {
                    const Expr &leaf = *expr.children[side];
                    const Expr &key  = *expr.children[1 - side];
                    if (leaf.kind == Expr::Kind::kVariable && key.kind == Expr::Kind::kConstant
                        && (key.constant_val & Bitmask(bw)) != 0)
                    {
                        return std::make_pair(leaf.var_index, key.constant_val & Bitmask(bw));
                    }
                }
                return std::nullopt;
            }

            // The constants the tree xors each variable with, in the order met.
            void CollectKeys(const Expr &expr, uint32_t bw, std::vector< std::vector< uint64_t > > &keys) {
                if (const auto keyed = KeyedLeaf(expr, bw); keyed && keyed->first < keys.size()) {
                    auto &found = keys[keyed->first];
                    if (llvm::find(found, keyed->second) == found.end()) {
                        found.push_back(keyed->second);
                    }
                }
                for (const auto &child : expr.children) {
                    CollectKeys(*child, bw, keys);
                }
            }

            // `expr` with each variable `v` that has a key read as `v ^ key[v]`.
            // Where the tree itself xors `v` with a constant, or compares it with
            // one, the key goes into that constant: `(v ^ k) ^ c` is `v ^ (k ^ c)`
            // and `(v ^ k) == c` is `v == (k ^ c)`. Xor being its own inverse, the
            // same call reads the tree over the keyed variables and puts a rewrite
            // found over them back over the tree's own.
            std::unique_ptr< Expr > Rekey(
                const Expr &expr, const std::vector< std::optional< uint64_t > > &key, uint32_t bw
            ) {
                const auto key_of = [&](const Expr &node) -> std::optional< uint64_t > {
                    if (node.kind != Expr::Kind::kVariable || node.var_index >= key.size()) {
                        return std::nullopt;
                    }
                    return key[node.var_index];
                };
                if (expr.kind == Expr::Kind::kXor || expr.kind == Expr::Kind::kCmpEq) {
                    for (size_t side = 0; side < 2; ++side) {
                        const Expr &leaf     = *expr.children[side];
                        const Expr &constant = *expr.children[1 - side];
                        const auto leaf_key  = key_of(leaf);
                        if (!leaf_key || constant.kind != Expr::Kind::kConstant) {
                            continue;
                        }
                        const uint64_t folded = (constant.constant_val ^ *leaf_key) & Bitmask(bw);
                        if (expr.kind == Expr::Kind::kXor) {
                            if (folded == 0) {
                                return Expr::Variable(leaf.var_index);
                            }
                            return Expr::BitwiseXor(Expr::Variable(leaf.var_index), Expr::Constant(folded));
                        }
                        return Expr::CmpEq(Expr::Variable(leaf.var_index), Expr::Constant(folded));
                    }
                }
                if (const auto leaf_key = key_of(expr)) {
                    return Expr::BitwiseXor(Expr::Variable(expr.var_index), Expr::Constant(*leaf_key));
                }
                auto copy          = std::make_unique< Expr >();
                copy->kind         = expr.kind;
                copy->constant_val = expr.constant_val;
                copy->var_index    = expr.var_index;
                for (const auto &child : expr.children) {
                    copy->children.push_back(Rekey(*child, key, bw));
                }
                return copy;
            }

        } // namespace keyed_leaf_reading

        // A tree the search turned down, read again over the keyed values of its
        // leaves.
        //
        // An obfuscator that stores a value encrypted with a constant key reads it
        // back as `v ^ k` and computes on that, and once part of such a tree has
        // been rewritten, or a comparison stands in for the borrow of `(v ^ k) - 1`,
        // the tree reads `v` both through the key and bare: `v == k`, `v >> 1`,
        // `v & k`. The search probes its variables at structured points - the
        // Boolean ones, single bits, the boundaries a comparison turns on - and
        // over `v` those land on points of `v ^ k` with no structure at all. The
        // same tree read over `y = v ^ k` puts the probes where the tree's own
        // arithmetic turns: `select(v == k, -2, 2^63 - 2) + ((v ^ k) - 1 >> 1) -
        // (v >> 1 ^ ~(k >> 1) & (2^63 - 1))` is `(v ^ k) - 2`, out of every
        // technique's reach over `v` and found at once over `y`.
        //
        // `y` is `v` under a bijection, so the tree over `y` is the same function
        // and a rewrite of it holds for every `y`, which is every `v`. Each
        // variable the tree xors with a constant is read through that key, the
        // reading goes through the search and the reading of conditions as it
        // would for the tree itself (`ProposeRewriteAsRead`), and the answer is
        // put back with the key around each such variable - the tree's own
        // function, which `VerifyCandidate` then checks against the tree as it
        // checks any rewrite. A variable xored with several constants is read
        // through each in turn, a bounded number of times.
        OutcomeCache::Entry ProposeKeyedLeafRewrite(
            const MBACandidate &cand, const CobraPassOptions &options, CobraStatistics &stats
        ) {
            using namespace keyed_leaf_reading;
            if (cand.expr == nullptr) {
                return nullptr;
            }
            const uint32_t bw    = cand.bitwidth;
            const auto variables = static_cast< uint32_t >(cand.var_names.size());
            std::vector< std::vector< uint64_t > > keys(variables);
            CollectKeys(*cand.expr, bw, keys);
            size_t readings = 0;
            for (const auto &found : keys) {
                readings = std::max(readings, found.size());
            }
            // Each reading is a search and the proofs behind it.
            constexpr size_t kMaxReadings = 2;
            readings = std::min(readings, kMaxReadings);

            std::string reasons;
            for (size_t reading = 0; reading < readings; ++reading) {
                std::vector< std::optional< uint64_t > > key(variables);
                for (uint32_t variable = 0; variable < variables; ++variable) {
                    if (reading < keys[variable].size()) {
                        key[variable] = keys[variable][reading];
                    }
                }
                // What the search and the proof read of a candidate (the copy a
                // worker is handed), over the keyed variables. A keyed variable
                // keeps nothing known of the leaf: those are facts about `v`.
                MBACandidate keyed;
                keyed.root          = nullptr;
                keyed.var_names     = cand.var_names;
                keyed.bitwidth      = bw;
                keyed.expr          = Rekey(*cand.expr, key, bw);
                keyed.evaluator     = Evaluator::FromExpr(*keyed.expr, bw);
                keyed.sig           = EvaluateBooleanSignature(*keyed.expr, variables, bw);
                keyed.demanded_mask = cand.demanded_mask;
                keyed.leaf_bits     = cand.leaf_bits;
                keyed.leaf_widths   = cand.leaf_widths;
                keyed.holds_comparison = cand.holds_comparison;
                for (uint32_t variable = 0; variable < variables; ++variable) {
                    if (!key[variable]) {
                        continue;
                    }
                    if (variable < keyed.leaf_bits.size()) {
                        keyed.leaf_bits[variable] = LeafBits{};
                    }
                    if (variable < keyed.leaf_widths.size()) {
                        keyed.leaf_widths[variable] = 0;
                    }
                }
                keyed.tree_size   = cand.tree_size;
                keyed.node_limit  = cand.node_limit;
                keyed.fingerprint = cand.fingerprint;
                ++stats.keyed_leaf_trees;

                SolveVerdict verdict = SolveVerdict::kUnsolved;
                const auto found     = ProposeRewriteAsRead(keyed, options, verdict, stats);
                if (found == nullptr) {
                    reasons += (reasons.empty() ? "" : "; ") + RejectReason();
                    continue;
                }
                auto rewrite = CloneExpr(*found->expr);
                if (!found->real_var_positions.empty()) {
                    RemapVarIndices(*rewrite, found->real_var_positions);
                }
                auto restored = Rekey(*rewrite, key, bw);
                if (!IsBetter(ComputeCost(*restored).cost, ComputeCost(*cand.expr).cost)) {
                    reasons += (reasons.empty() ? "" : "; ") + std::string("not cheaper: ")
                        + RenderSSA(*restored, cand.var_names);
                    continue;
                }
                ++stats.keyed_leaf_found;
                return std::make_shared< const CandidateOutcome >(CandidateOutcome{
                    .expr               = std::move(restored),
                    .real_vars          = {},
                    .real_var_positions = {},
                    .accepted_unknown   = false,
                    .verified           = false,
                    .boolean_reading    = found->boolean_reading });
            }
            if (readings != 0) {
                RejectReason() = "keyed-leaf reading: " + reasons;
            }
            return nullptr;
        }

        // The tree as a bitwise function of one or two of its own subterms
        // (`CobraPassOptions::subterm_reading`, `ReadAsBitwiseOfSubterms`), when
        // that is cheaper than the tree. Unproved: `VerifyCandidate` proves it.
        OutcomeCache::Entry ProposeSubtermRewrite(const MBACandidate &cand, CobraStatistics &stats) {
            if (cand.expr == nullptr) {
                return nullptr;
            }
            ++stats.subterm_trees;
            Options opts{ .bitwidth = cand.bitwidth, .max_vars = 2, .spot_check = true };
            auto answer = ReadAsBitwiseOfSubterms(
                *cand.expr, static_cast< uint32_t >(cand.var_names.size()), cand.bitwidth, opts
            );
            if (answer == nullptr) {
                RejectReason() = "subterm reading: no subterm whose bits decide the root's";
                return nullptr;
            }
            if (!IsBetter(ComputeCost(*answer).cost, ComputeCost(*cand.expr).cost)) {
                RejectReason() = "subterm reading: not cheaper: " + RenderSSA(*answer, cand.var_names);
                return nullptr;
            }
            ++stats.subterm_found;
            return std::make_shared< const CandidateOutcome >(CandidateOutcome{
                .expr               = std::move(answer),
                .real_vars          = {},
                .real_var_positions = {},
                .accepted_unknown   = false,
                .verified           = false });
        }

        // Whether the affine reading has a cheaper answer for the group of a
        // root's sum `group` (`SumGroupSliceMbaCandidates`).
        bool AffineGroup(const MBACandidate &group) {
            if (group.expr == nullptr || group.var_names.size() != group.leaf_widths.size()) {
                return false;
            }
            std::vector< std::unique_ptr< Expr > > leaves;
            for (uint32_t index = 0; index < group.var_names.size(); ++index) {
                leaves.push_back(LeafExpr(group, index));
            }
            const auto answer = ReadAsAffineOfLeaves(*group.expr, leaves, group.bitwidth, group.demanded_mask);
            return answer != nullptr && IsBetter(ComputeCost(*answer).cost, ComputeCost(*group.expr).cost);
        }

        // The tree as an affine function of its leaves xored with a constant
        // (`CobraPassOptions::affine_reading`, `ReadAsAffineOfLeaves`), when that
        // is cheaper than the tree. Unproved: `VerifyCandidate` proves it.
        OutcomeCache::Entry ProposeAffineRewrite(const MBACandidate &cand, CobraStatistics &stats) {
            if (cand.expr == nullptr || cand.var_names.size() != cand.leaf_widths.size()) {
                return nullptr;
            }
            ++stats.affine_trees;
            std::vector< std::unique_ptr< Expr > > leaves;
            leaves.reserve(cand.var_names.size());
            for (uint32_t index = 0; index < cand.var_names.size(); ++index) {
                leaves.push_back(LeafExpr(cand, index));
            }
            auto answer = ReadAsAffineOfLeaves(*cand.expr, leaves, cand.bitwidth, cand.demanded_mask);
            if (answer == nullptr) {
                RejectReason() = "affine reading: no affine function of the leaves";
                return nullptr;
            }
            if (!IsBetter(ComputeCost(*answer).cost, ComputeCost(*cand.expr).cost)) {
                RejectReason() = "affine reading: not cheaper: " + RenderSSA(*answer, cand.var_names);
                return nullptr;
            }
            ++stats.affine_found;
            return std::make_shared< const CandidateOutcome >(CandidateOutcome{
                .expr               = std::move(answer),
                .real_vars          = {},
                .real_var_positions = {},
                .accepted_unknown   = false,
                .verified           = false,
                .affine_reading     = true });
        }

        // Generic 1-variable two-valued comparison & constant probe
        // (`zext(x == C)`, `sext(x == C)`, `select(x == C, v1, v0)`,
        // `select(x <s 0, v1, v0)`, `select(x <u C, v1, v0)`). Unproved: only
        // runs with `z3_verify` on, and `VerifyCandidate` proves it over all inputs.
        OutcomeCache::Entry ProposeComparisonRewrite(
            const MBACandidate &cand, const CobraPassOptions &options
        ) {
            if (!options.z3_verify || cand.expr == nullptr || cand.var_names.size() != 1
                || cand.comparison_free_only || cand.bitwidth < 2 || cand.bitwidth > 64)
            {
                return nullptr;
            }
            const uint32_t bw   = cand.bitwidth;
            const uint64_t mask = Bitmask(bw);
            const uint64_t dm   = cand.demanded_mask & mask;
            if (dm == 0) {
                return nullptr;
            }
            const uint32_t lw = (!cand.leaf_widths.empty() && cand.leaf_widths[0] != 0
                                 && cand.leaf_widths[0] < bw)
                ? cand.leaf_widths[0]
                : bw;
            const uint64_t lmask = Bitmask(lw);
            const LeafBits lb = !cand.leaf_bits.empty() ? cand.leaf_bits[0] : LeafBits{};
            const auto constrain = [&](uint64_t v) {
                return ((v & lmask) & ~lb.zero) | (lb.one & lmask);
            };

            // Collect candidate constants from the expression tree (`c`, `c-1`, `c+1`, `-c`)
            // and bitmasks applied via `kAnd(_, Const)` so masked branchless zero/equality
            // tests such as `(-(%x & 3)) & M` or `(((%x & 0xFFFFFFFF) ^ 1) - 1) >> 56` are
            // detected directly at full-tree level.
            llvm::SmallVector< uint64_t, 48 > tree_consts;
            llvm::SmallVector< uint64_t, 8 > tree_masks;
            const auto add_mask = [&](uint64_t m) {
                m &= lmask;
                if (m != 0 && m != lmask && tree_masks.size() < 8
                    && !llvm::is_contained(tree_masks, m))
                {
                    tree_masks.push_back(m);
                }
            };
            const auto add_c = [&](uint64_t v) {
                const uint64_t cv = constrain(v);
                if (tree_consts.size() < 48 && !llvm::is_contained(tree_consts, cv)) {
                    tree_consts.push_back(cv);
                }
            };
            add_c(0);
            add_c(1);
            add_c(lmask);
            add_c(uint64_t{ 1 } << (lw - 1));
            add_c((uint64_t{ 1 } << (lw - 1)) - 1);
            if (lb.zero != 0) {
                add_mask(~lb.zero & lmask);
            }
            {
                std::vector< const Expr * > work{ cand.expr.get() };
                while (!work.empty() && tree_consts.size() < 48) {
                    const Expr *n = work.back();
                    work.pop_back();
                    if (n->kind == Expr::Kind::kAnd && n->children.size() == 2) {
                        if (n->children[1]->kind == Expr::Kind::kConstant) {
                            add_mask(n->children[1]->constant_val & mask);
                        } else if (n->children[0]->kind == Expr::Kind::kConstant) {
                            add_mask(n->children[0]->constant_val & mask);
                        }
                    }
                    if (n->kind == Expr::Kind::kConstant) {
                        const uint64_t c = n->constant_val & mask;
                        add_c(c);
                        add_c(c - 1);
                        add_c(c + 1);
                        add_c(0ULL - c);
                        add_c(~c);
                        if (lw < bw) {
                            const uint64_t cl = c & lmask;
                            add_c(cl);
                            add_c(cl - 1);
                            add_c(cl + 1);
                            add_c((0ULL - cl) & lmask);
                        }
                    }
                    for (const auto &ch : n->children) {
                        work.push_back(ch.get());
                    }
                }
            }
            for (const uint64_t m : tree_masks) {
                add_c(m);
                add_c(~m);
            }

            std::vector< uint64_t > xs;
            std::vector< uint64_t > ys;
            xs.reserve(tree_consts.size() + 64);
            ys.reserve(tree_consts.size() + 64);
            uint64_t state = 0xC0B4A1D5EED51234ULL ^ cand.fingerprint.structure;
            const auto next = [&] {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                return state;
            };
            for (const uint64_t c : tree_consts) {
                xs.push_back(c);
            }
            for (unsigned i = 0; i < 64; ++i) {
                xs.push_back(constrain(next()));
            }

            llvm::SmallVector< uint64_t, 4 > distinct;
            for (const uint64_t x : xs) {
                const uint64_t y = EvalExpr(*cand.expr, { x }, bw) & dm;
                ys.push_back(y);
                if (!llvm::is_contained(distinct, y)) {
                    distinct.push_back(y);
                    if (distinct.size() > 2) {
                        return nullptr;
                    }
                }
            }
            if (distinct.empty()) {
                return nullptr;
            }
            if (distinct.size() == 1) {
                auto ans = Expr::Constant(distinct[0]);
                if (!IsBetter(ComputeCost(*ans).cost, ComputeCost(*cand.expr).cost)) {
                    return nullptr;
                }
                return std::make_shared< const CandidateOutcome >(CandidateOutcome{
                    .expr = std::move(ans), .verified = false, .affine_reading = true });
            }

            const uint64_t v0 = distinct[0];
            const uint64_t v1 = distinct[1];
            const auto build_pick = [&](std::unique_ptr< Expr > cmp, uint64_t when_true,
                                        uint64_t when_false) -> std::unique_ptr< Expr > {
                when_true &= mask;
                when_false &= mask;
                if (when_false == 0 && when_true == 1) {
                    return cmp;
                }
                if (when_false == 1 && when_true == 0) {
                    return Expr::BitwiseXor(std::move(cmp), Expr::Constant(1));
                }
                if (when_false == 0 && when_true == mask) {
                    return Expr::Negate(std::move(cmp));
                }
                if (when_false == mask && when_true == 0) {
                    return Expr::Negate(Expr::BitwiseXor(std::move(cmp), Expr::Constant(1)));
                }
                // `ReadTwoValued` / `IRReconstructor` lowers `B ^ ((A ^ B) & -c)`
                // directly into `select(cmp, A, B)` when `two_valued_selects` is on.
                return Expr::BitwiseXor(
                    Expr::Constant(when_false),
                    Expr::BitwiseAnd(
                        Expr::BitwiseXor(Expr::Constant(when_true), Expr::Constant(when_false)),
                        Expr::Negate(std::move(cmp))
                    )
                );
            };
            const auto try_proposal = [&](std::unique_ptr< Expr > prop) -> OutcomeCache::Entry {
                if (prop == nullptr) {
                    return nullptr;
                }
                for (size_t i = 0; i < xs.size(); ++i) {
                    if ((EvalExpr(*prop, { xs[i] }, bw) & dm) != ys[i]) {
                        return nullptr;
                    }
                }
                // `two_valued_selects` collapses `B ^ ((A ^ B) & -cmp)` to 2 LLVM ops
                // (`icmp` + `select`), so accept whenever the input AST has >= 4 nodes
                // or the proposal is strictly cheaper in AST cost.
                if (CountNodes(*cand.expr) < 4
                    && !IsBetter(ComputeCost(*prop).cost, ComputeCost(*cand.expr).cost))
                {
                    return nullptr;
                }
                return std::make_shared< const CandidateOutcome >(CandidateOutcome{
                    .expr = std::move(prop), .verified = false, .affine_reading = true });
            };
            auto make_leaf = [&]() -> std::unique_ptr< Expr > {
                return LeafExpr(cand, 0);
            };

            // 1. Equality against a unique witness value `x == C`.
            for (const uint64_t rare : { v0, v1 }) {
                const uint64_t common = (rare == v0) ? v1 : v0;
                uint64_t witness      = 0;
                unsigned hits         = 0;
                for (size_t i = 0; i < xs.size(); ++i) {
                    if (ys[i] == rare) {
                        if (hits == 0 || xs[i] != witness) {
                            witness = xs[i];
                            ++hits;
                            if (hits > 1) {
                                break;
                            }
                        }
                    }
                }
                if (hits == 1) {
                    auto cmp = Expr::CmpEq(make_leaf(), Expr::Constant(witness));
                    if (auto found = try_proposal(build_pick(std::move(cmp), rare, common))) {
                        return found;
                    }
                }
                // 1b. Masked equality `(x & M) == witness` for bitmasks appearing in the tree.
                for (const uint64_t m : tree_masks) {
                    uint64_t mw      = 0;
                    unsigned mhits   = 0;
                    for (size_t i = 0; i < xs.size(); ++i) {
                        if (ys[i] == rare) {
                            const uint64_t xm = xs[i] & m;
                            if (mhits == 0 || xm != mw) {
                                mw = xm;
                                ++mhits;
                                if (mhits > 1) {
                                    break;
                                }
                            }
                        }
                    }
                    if (mhits == 1) {
                        bool exact = true;
                        for (size_t i = 0; i < xs.size(); ++i) {
                            if (((xs[i] & m) == mw) != (ys[i] == rare)) {
                                exact = false;
                                break;
                            }
                        }
                        if (exact) {
                            auto cmp = Expr::CmpEq(
                                Expr::BitwiseAnd(make_leaf(), Expr::Constant(m)),
                                Expr::Constant(mw)
                            );
                            if (auto found = try_proposal(build_pick(std::move(cmp), rare, common))) {
                                return found;
                            }
                        }
                    }
                }
            }

            // 2. Sign bit test of the leaf at its own width `x <s 0`.
            {
                const uint64_t sign_bit = uint64_t{ 1 } << (lw - 1);
                bool match_direct       = true;
                bool match_inv          = true;
                for (size_t i = 0; i < xs.size(); ++i) {
                    const bool neg = (xs[i] & sign_bit) != 0;
                    if ((neg ? v1 : v0) != ys[i]) {
                        match_direct = false;
                    }
                    if ((neg ? v0 : v1) != ys[i]) {
                        match_inv = false;
                    }
                }
                if (match_direct || match_inv) {
                    auto cmp = lw == bw
                        ? Expr::CmpSlt(Expr::Variable(0), Expr::Constant(0))
                        : Expr::CmpUlt(
                              Expr::Constant(sign_bit - 1),
                              Expr::BitwiseAnd(Expr::Variable(0), Expr::Constant(lmask))
                          );
                    const uint64_t wt = match_direct ? v1 : v0;
                    const uint64_t wf = match_direct ? v0 : v1;
                    if (auto found = try_proposal(build_pick(std::move(cmp), wt, wf))) {
                        return found;
                    }
                }
            }

            // 3. Unsigned bound `x <u C` for tree constants.
            for (const uint64_t bound : tree_consts) {
                if (bound == 0) {
                    continue;
                }
                bool match_direct = true;
                bool match_inv    = true;
                for (size_t i = 0; i < xs.size(); ++i) {
                    const bool lt = xs[i] < bound;
                    if ((lt ? v1 : v0) != ys[i]) {
                        match_direct = false;
                    }
                    if ((lt ? v0 : v1) != ys[i]) {
                        match_inv = false;
                    }
                }
                if (match_direct || match_inv) {
                    auto cmp          = Expr::CmpUlt(make_leaf(), Expr::Constant(bound));
                    const uint64_t wt = match_direct ? v1 : v0;
                    const uint64_t wf = match_direct ? v0 : v1;
                    if (auto found = try_proposal(build_pick(std::move(cmp), wt, wf))) {
                        return found;
                    }
                }
            }
            return nullptr;
        }

        // `ProposeRewriteAsRead`, and where it finds nothing at all, the tree with
        // its masked leaves free (`ProposeFreeLeafRewrite`) and over the keyed
        // values of its leaves (`ProposeKeyedLeafRewrite`). A rewrite found but
        // not cheaper is not asked about again: freeing a leaf only drops a mask,
        // and keying one only moves the constants.
        OutcomeCache::Entry ProposeRewrite(
            const MBACandidate &cand, const CobraPassOptions &options, SolveVerdict &verdict,
            CobraStatistics &stats, bool allow_comparison_probe = true
        ) {
            RestedOnUnknown() = false;
            // Zero-leaf candidates (e.g. expressions whose demanded bits proved
            // every operand dead during collection) evaluate directly to a constant.
            if (cand.var_names.empty() && cand.expr != nullptr && cand.bitwidth >= 1
                && cand.bitwidth <= 64)
            {
                const uint64_t val =
                    EvalExpr(*cand.expr, {}, cand.bitwidth) & cand.demanded_mask & Bitmask(cand.bitwidth);
                verdict = SolveVerdict::kSolved;
                return std::make_shared< const CandidateOutcome >(CandidateOutcome{
                    .expr               = Expr::Constant(val),
                    .real_vars          = {},
                    .real_var_positions = {},
                    .accepted_unknown   = false,
                    .verified           = false,
                    .affine_reading     = true });
            }
            const bool cut = IsBooleanCutLimit(cand.node_limit);
            // A rewrite of a cut taken for a `select` on a narrow comparison is
            // taken only when it compares nothing (`comparison_free_only`).
            const auto compares_nothing = [&](OutcomeCache::Entry entry) -> OutcomeCache::Entry {
                if (!cand.comparison_free_only || entry == nullptr || entry->expr == nullptr
                    || !ContainsComparison(*entry->expr))
                {
                    return entry;
                }
                RejectReason() = "the rewrite of a narrow comparison's cut compares";
                return nullptr;
            };
            // The affine reading is a probe of the leaves, cheap next to any
            // search. What it finds stands beside what the search finds, and the
            // cheaper of the two is the rewrite; where the search finds nothing,
            // it is the rewrite, and the readings after the search are not asked.
            const OutcomeCache::Entry affine =
                options.affine_reading ? ProposeAffineRewrite(cand, stats) : nullptr;
            const OutcomeCache::Entry cmp_probe =
                (allow_comparison_probe && !cut && cand.var_names.size() == 1)
                ? compares_nothing(ProposeComparisonRewrite(cand, options))
                : nullptr;
            // If `cmp_probe` witnessed two distinct values on a 1-variable tree
            // (by probing `tree_consts ± 1`), a constant proposed by `affine`
            // from random probes alone is already refuted.
            const bool affine_constant_refuted = affine != nullptr && affine->expr != nullptr
                && affine->expr->kind == Expr::Kind::kConstant && cmp_probe != nullptr
                && cmp_probe->expr != nullptr && cmp_probe->expr->kind != Expr::Kind::kConstant;
            const OutcomeCache::Entry live_affine = affine_constant_refuted ? nullptr : affine;
            // Short-circuit immediately when the cheap affine or comparison probe
            // already found a constant or single-variable rewrite (cost <= 1): no
            // search can beat 0 instructions, and skipping full synthesis avoids
            // wasted work.
            if (live_affine != nullptr && live_affine->expr != nullptr
                && (live_affine->expr->kind == Expr::Kind::kConstant
                    || live_affine->expr->kind == Expr::Kind::kVariable))
            {
                verdict = SolveVerdict::kSolved;
                return live_affine;
            }
            if (cmp_probe != nullptr && cmp_probe->expr != nullptr
                && cmp_probe->expr->kind == Expr::Kind::kConstant)
            {
                verdict = SolveVerdict::kSolved;
                return cmp_probe;
            }
            // On a tie the sum: `lo + 1` and not `-(~lo)`, the form the rest of
            // LLVM reads and folds further.
            const auto or_affine = [&](OutcomeCache::Entry found) -> OutcomeCache::Entry {
                OutcomeCache::Entry best = std::move(found);
                if (live_affine != nullptr
                    && (best == nullptr
                        || !IsBetter(ComputeCost(*best->expr).cost, ComputeCost(*live_affine->expr).cost)))
                {
                    best    = live_affine;
                    verdict = SolveVerdict::kSolved;
                }
                if (cmp_probe != nullptr) {
                    ExprCost cmp_cost = ComputeCost(*cmp_probe->expr).cost;
                    // When `two_valued_selects` is enabled, `ProposeComparisonRewrite`'s
                    // `B ^ ((A ^ B) & -cmp)` wrapper lowers directly to a single `select`
                    // instruction rather than 4 arithmetic/bitwise ops.
                    if (options.two_valued_selects
                        && cmp_probe->expr->kind == Expr::Kind::kXor
                        && cmp_probe->expr->children.size() == 2
                        && cmp_probe->expr->children[0]->kind == Expr::Kind::kConstant
                        && cmp_probe->expr->children[1]->kind == Expr::Kind::kAnd
                        && cmp_cost.weighted_size > 6)
                    {
                        cmp_cost.weighted_size -= 6;
                    }
                    if (best == nullptr || IsBetter(cmp_cost, ComputeCost(*best->expr).cost)) {
                        best    = cmp_probe;
                        verdict = SolveVerdict::kSolved;
                    }
                }
                return best;
            };
            auto outcome = compares_nothing(ProposeRewriteAsRead(cand, options, verdict, stats));
            if (outcome != nullptr) {
                return or_affine(outcome);
            }
            if (cand.comparison_free_only) {
                verdict = SolveVerdict::kUnsolved;
            }
            if (live_affine != nullptr || cmp_probe != nullptr || verdict != SolveVerdict::kUnsolved) {
                return or_affine(outcome);
            }
            // The cut taken for a `select` on a narrow comparison was read with its
            // conditions as variables only, and its tree holds the comparison
            // exactly - held zero-extended, as a comparison at the tree width is.
            // So the readings every other candidate is given read it as they read
            // that one: a carry picked by `x == 0` on the narrow `x` and added into
            // halvings of `zext x` is `zext x` once the comparison is read with the
            // value it compares.
            const std::string reason = RejectReason();
            const auto append = [&] {
                RejectReason() = reason
                    + (RejectReason().empty() || RejectReason() == reason ? "" : "; " + RejectReason());
            };
            const auto cmp_free_if_cut = [&](OutcomeCache::Entry entry) -> OutcomeCache::Entry {
                if (cut && entry != nullptr && entry->expr != nullptr
                    && ContainsComparison(*entry->expr))
                {
                    return nullptr;
                }
                return entry;
            };
            if (cut) {
                if (auto ordinary =
                        cmp_free_if_cut(compares_nothing(ProposeOrdinaryRewrite(cand, options, verdict, stats))))
                {
                    return ordinary;
                }
                verdict = SolveVerdict::kUnsolved;
                append();
                if (!cand.comparison_free_only) {
                    if (auto freed = cmp_free_if_cut(ProposeFreeLeafRewrite(cand, options, stats))) {
                        verdict = SolveVerdict::kSolved;
                        return freed;
                    }
                    return or_affine(outcome);
                }
            }
            if (auto freed = compares_nothing(ProposeFreeLeafRewrite(cand, options, stats))) {
                verdict = SolveVerdict::kSolved;
                return freed;
            }
            append();
            const std::string so_far = RejectReason();
            if (auto keyed = compares_nothing(ProposeKeyedLeafRewrite(cand, options, stats))) {
                verdict = SolveVerdict::kSolved;
                return keyed;
            }
            RejectReason() = so_far
                + (RejectReason().empty() || RejectReason() == so_far ? ""
                                                                      : "; " + RejectReason());
            if (options.subterm_reading) {
                const std::string before = RejectReason();
                if (auto subterms = compares_nothing(ProposeSubtermRewrite(cand, stats))) {
                    verdict = SolveVerdict::kSolved;
                    return subterms;
                }
                RejectReason() = before
                    + (RejectReason().empty() || RejectReason() == before ? "" : "; " + RejectReason());
            }
            return nullptr;
        }

        // `COBRA_RING_CHECK=1`: every ring proof is also checked by evaluating both
        // sides on random and boundary inputs, and one they disagree on is
        // reported and not taken. A check on the prover, not a proof: for
        // validating it on a real workload.
        bool RingProofSurvivesSampling(const Expr &lhs, const Expr &rhs, const MBACandidate &cand) {
            static const bool check = std::getenv("COBRA_RING_CHECK") != nullptr;
            if (!check) {
                return true;
            }
            const auto variables = static_cast< uint32_t >(cand.var_names.size());
            const uint64_t mask  = Bitmask(cand.bitwidth);
            uint64_t state       = 0x9E3779B97F4A7C15ULL ^ std::hash< std::string >{}(Render(lhs, cand.var_names, cand.bitwidth));
            const auto next      = [&] {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                return state;
            };
            static const uint64_t kBoundary[] = { 0, 1, 2, ~uint64_t{ 0 }, ~uint64_t{ 0 } - 1,
                                                  uint64_t{ 1 } << 63, (uint64_t{ 1 } << 63) - 1 };
            std::vector< uint64_t > values(variables);
            for (int round = 0; round < 4096; ++round) {
                for (auto &value : values) {
                    value = (round < 64 ? kBoundary[next() % 7] : next()) & mask;
                }
                if (EvalExpr(lhs, values, cand.bitwidth) != EvalExpr(rhs, values, cand.bitwidth)) {
                    llvm::errs() << "CoBRA: COBRA_RING_CHECK: a ring proof does not survive sampling\n  lhs "
                                 << Render(lhs, cand.var_names, cand.bitwidth) << "\n  rhs "
                                 << Render(rhs, cand.var_names, cand.bitwidth) << "\n";
                    return false;
                }
            }
            return true;
        }

        // Whether `value` is never `undef` - it may still be poison - however
        // far beneath it the values that settle the question are. LLVM's own
        // answer (`isGuaranteedNotToBeUndef`) gives up six operands down, and
        // a leaf CoBRA reads is often deeper than that above them: a hash of
        // two loads the host marks `!noundef` is a dozen operations over them,
        // each of which only passes `undef` on. A leaf that is not `undef`
        // never needed the freeze the depth limit made it pay for - and a
        // frozen leaf matches nothing the function already computes from it,
        // so the rewrite is built afresh beside what is there and is priced
        // out, or kept as a second copy no pass relates to the first.
        //
        // The walk goes through the instructions that make no `undef` of
        // operands that are not - arithmetic, casts, comparisons, `select`,
        // `getelementptr`, phis, and the intrinsics that compute from their
        // operands alone (`abs`, the minima and maxima, funnel shifts, byte and
        // bit counts and reversals, saturating arithmetic) - and asks LLVM
        // about every other value:
        // constants, `noundef` arguments, `!noundef` loads, `noundef` call
        // results and `freeze` answer yes there, any other load or call no.
        // The answer is for the whole cone at once: one value in it that may
        // be `undef` makes the leaf one that may be, since every instruction
        // walked through passes it on.
        //
        // A phi is asked about all of its incoming values, and a value met
        // again on its own path - the back edge of a loop counter - is taken
        // to be what the rest of its cycle shows. That is sound because the
        // answer covers the whole cone: whenever the program computes a value
        // of it, the operands read were computed before (an instruction's
        // operands dominate it, and a phi reads the value of the edge just
        // taken), so by induction over the run, if every value the cone reads
        // from outside itself is defined, every value in it is - the first
        // value of a cycle the program computes reads the cycle's entry from
        // outside. An instruction in a block nothing reaches, one reading
        // itself say, is never computed, and nothing is claimed of it.
        //
        // `proved` holds what earlier walks answered yes for - each value of a
        // cone that answers yes is itself never `undef` - and one walk visits
        // at most `kNeverUndefBudget` values: past that the answer is no, as
        // LLVM's is past its depth.
        constexpr size_t kNeverUndefBudget = 4096;

        // An intrinsic whose result is a function of its operands' values, with
        // no `undef` made of operands that are not.
        bool ComputesFromOperandsAlone(llvm::Intrinsic::ID id) {
            switch (id) {
                case llvm::Intrinsic::abs:
                case llvm::Intrinsic::smax:
                case llvm::Intrinsic::smin:
                case llvm::Intrinsic::umax:
                case llvm::Intrinsic::umin:
                case llvm::Intrinsic::fshl:
                case llvm::Intrinsic::fshr:
                case llvm::Intrinsic::bswap:
                case llvm::Intrinsic::bitreverse:
                case llvm::Intrinsic::ctpop:
                case llvm::Intrinsic::ctlz:
                case llvm::Intrinsic::cttz:
                case llvm::Intrinsic::sadd_sat:
                case llvm::Intrinsic::ssub_sat:
                case llvm::Intrinsic::uadd_sat:
                case llvm::Intrinsic::usub_sat:
                    return true;
                default:
                    return false;
            }
        }

        bool NeverUndef(const llvm::Value *value, llvm::SmallPtrSetImpl< const llvm::Value * > &proved) {
            if (proved.contains(value)) {
                return true;
            }
            llvm::SmallPtrSet< const llvm::Value *, 32 > visited;
            llvm::SmallVector< const llvm::Value *, 32 > pending{ value };
            while (!pending.empty()) {
                const llvm::Value *current = pending.pop_back_val();
                if (proved.contains(current) || !visited.insert(current).second) {
                    continue;
                }
                if (visited.size() > kNeverUndefBudget) {
                    return false;
                }
                const auto *inst = llvm::dyn_cast< llvm::Instruction >(current);
                if (const auto *intrinsic = llvm::dyn_cast_or_null< llvm::IntrinsicInst >(inst);
                    intrinsic != nullptr && ComputesFromOperandsAlone(intrinsic->getIntrinsicID()))
                {
                    for (const llvm::Value *operand : intrinsic->args()) {
                        pending.push_back(operand);
                    }
                    continue;
                }
                const bool passes_on = inst != nullptr
                    && (llvm::isa< llvm::BinaryOperator >(inst) || llvm::isa< llvm::CastInst >(inst)
                        || llvm::isa< llvm::CmpInst >(inst) || llvm::isa< llvm::SelectInst >(inst)
                        || llvm::isa< llvm::GetElementPtrInst >(inst) || llvm::isa< llvm::PHINode >(inst));
                if (!passes_on) {
                    if (!llvm::isGuaranteedNotToBeUndef(current)) {
                        return false;
                    }
                    continue;
                }
                for (const llvm::Value *operand : inst->operands()) {
                    pending.push_back(operand);
                }
            }
            proved.insert(visited.begin(), visited.end());
            return true;
        }

        // The leaves whose poison is the root's poison: reached from the root
        // along operands that pass poison on - every operand of every
        // operation, except a `select`'s arms (only the arm taken is read), a
        // `freeze`'s operand (it stops poison) and a phi's (only one arm is
        // read). The root is poison wherever such a leaf is, so a rewrite that
        // reads one adds no poison and the leaf needs no freeze for it.
        //
        // `through_both_arms` (a rewrite of the boolean reading) also follows a
        // `select` into its arms for the leaves both of them carry: such a leaf
        // is poison in the arm taken whichever it is, so the `select` is poison
        // with it. A condition the reading puts back over a value chosen by a
        // `select` reads what both arms are computed from - a hash and its
        // negation, say - and frozen for the arm it could have skipped, that leaf
        // matches nothing the function holds.
        llvm::DenseSet< const llvm::Value * > LeavesPoisoningBothArms(const MBACandidate &cand);

        llvm::DenseSet< const llvm::Value * > LeavesPoisoningTheRoot(
            const MBACandidate &cand, bool through_both_arms = false
        ) {
            if (through_both_arms) {
                return LeavesPoisoningBothArms(cand);
            }
            const llvm::DenseSet< const llvm::Value * > tree(cand.tree.begin(), cand.tree.end());
            const llvm::DenseSet< const llvm::Value * > leaves(
                cand.leaf_values.begin(), cand.leaf_values.end()
            );
            llvm::DenseSet< const llvm::Value * > seen;
            llvm::DenseSet< const llvm::Value * > poisoning;
            llvm::SmallVector< const llvm::Value *, 32 > pending{ cand.root };
            while (!pending.empty()) {
                const llvm::Value *value = pending.pop_back_val();
                if (!seen.insert(value).second) {
                    continue;
                }
                if (leaves.contains(value)) {
                    poisoning.insert(value);
                    continue;
                }
                const auto *inst = llvm::dyn_cast< llvm::Instruction >(value);
                if (inst == nullptr || !tree.contains(inst) || llvm::isa< llvm::FreezeInst >(inst)
                    || llvm::isa< llvm::PHINode >(inst))
                {
                    continue;
                }
                if (const auto *select = llvm::dyn_cast< llvm::SelectInst >(inst)) {
                    pending.push_back(select->getCondition());
                    continue;
                }
                for (const llvm::Value *operand : inst->operands()) {
                    pending.push_back(operand);
                }
            }
            return poisoning;
        }

        llvm::DenseSet< const llvm::Value * > LeavesPoisoningBothArms(const MBACandidate &cand) {
            const llvm::DenseSet< const llvm::Value * > tree(cand.tree.begin(), cand.tree.end());
            const llvm::DenseSet< const llvm::Value * > leaves(
                cand.leaf_values.begin(), cand.leaf_values.end()
            );
            // The leaves whose poison makes each value poison, memoised: the tree is
            // a DAG, and a value read twice is asked about once.
            llvm::DenseMap< const llvm::Value *, llvm::DenseSet< const llvm::Value * > > poisons;
            const std::function< const llvm::DenseSet< const llvm::Value * > &(const llvm::Value *) >
                of = [&](const llvm::Value *value) -> const llvm::DenseSet< const llvm::Value * > & {
                if (auto found = poisons.find(value); found != poisons.end()) {
                    return found->second;
                }
                // Placed first, so a value met again on its own path (a phi the
                // collection looked through) reads as poisoning nothing.
                poisons[value];
                llvm::DenseSet< const llvm::Value * > result;
                const auto *inst = llvm::dyn_cast< llvm::Instruction >(value);
                if (leaves.contains(value)) {
                    result.insert(value);
                } else if (inst == nullptr || !tree.contains(inst) || llvm::isa< llvm::FreezeInst >(inst)
                           || llvm::isa< llvm::PHINode >(inst))
                {
                    // Stops poison, or is not part of the tree.
                } else if (const auto *select = llvm::dyn_cast< llvm::SelectInst >(inst)) {
                    const auto cond = of(select->getCondition());
                    result.insert(cond.begin(), cond.end());
                    const auto then_poisons = of(select->getTrueValue());
                    const auto &else_poisons = of(select->getFalseValue());
                    for (const auto *leaf : then_poisons) {
                        if (else_poisons.contains(leaf)) {
                            result.insert(leaf);
                        }
                    }
                } else {
                    for (const llvm::Value *operand : inst->operands()) {
                        const auto operand_poisons = of(operand);
                        result.insert(operand_poisons.begin(), operand_poisons.end());
                    }
                }
                return poisons[value] = std::move(result);
            };
            return of(cand.root);
        }

        // `COBRA_DETECT_DEBUG=1`: whether the per-candidate trace is on. The
        // detector prints the roots it declined under the same flag
        // (`DeclinedRoot`); this is for the gates the driver applies after a
        // candidate has been built.
        bool DetectDebug() {
            static const bool enabled = std::getenv("COBRA_DETECT_DEBUG") != nullptr;
            return enabled;
        }

        // CPU time this thread has run, in nanoseconds.
        uint64_t ThreadCpuNanoseconds() {
            timespec now{};
            if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &now) != 0) {
                return 0;
            }
            return static_cast< uint64_t >(now.tv_sec) * 1000000000ULL
                + static_cast< uint64_t >(now.tv_nsec);
        }

        // Whether a proof that ran out of its budget had the processor while it
        // ran. The budget is wall-clock time, so on a machine busy with other
        // work - other workers, the race's pool, the rest of the host - a
        // thread can be given a fraction of it and run out for that reason
        // alone. Such a timeout says nothing about the question, so it is not
        // recorded: recorded, it would stop the question being asked again for
        // the rest of the process.
        bool HadTheProcessor(uint64_t wall_nanoseconds, uint64_t cpu_nanoseconds) {
            return cpu_nanoseconds * 10 >= wall_nanoseconds * 7;
        }

        // How many times `z3_settings.timeout_ms` the proof of `cand` is given: one per
        // `kNodesPerBudget` instructions of its IR tree, at least one and at most
        // `max_budget_scale`. See `VerifyCandidate` for why the budget grows with the tree.
        // Whether `cand` reads its root wider than the root's type
        // (`read_narrow_roots_wide`).
        bool ReadWiderThanItsRoot(const MBACandidate &cand) {
            const auto *type = cand.root != nullptr ? cand.root->getType() : nullptr;
            return type != nullptr && type->isIntegerTy() && !type->isIntegerTy(1)
                && cand.slice_extension == SliceExtension::kNone
                && cand.bitwidth > type->getIntegerBitWidth();
        }

        // Whether a rewrite of `cand` is measured against a whole tree, shared
        // values and all, rather than against what it removes
        // (`MbaCostModel::kDyingInstructions`, the host's choice).
        bool PricedByTree(const MBACandidate &cand, const CobraPassOptions &options) {
            (void) cand;
            return options.cost_model == MbaCostModel::kTreeInstructions;
        }

        // The instructions a rewrite of `cand` has to come in under: the tree the
        // root reads, as if nothing else read it - at the root's own width for a
        // root read wider than its type (`own_width_tree_size`) - or what the
        // rewrite removes under `MbaCostModel::kDyingInstructions`.
        uint32_t Budget(const MBACandidate &cand, const CobraPassOptions &options) {
            if (!PricedByTree(cand, options)) {
                return cand.dying_count;
            }
            return ReadWiderThanItsRoot(cand) && cand.own_width_tree_size != 0 ? cand.own_width_tree_size
                                                                               : cand.tree_size;
        }

        // Whether `expr` reads only the low bits of what it reads below any bit
        // it computes: sums, products and bitwise operations, no right shift and
        // no comparison. Its low `n` bits are then the same expression computed
        // at `n` bits over the low `n` bits of its leaves.
        bool ReadsLowBitsOnly(const Expr &expr) {
            if (expr.kind == Expr::Kind::kShr || IsComparison(expr.kind)) {
                return false;
            }
            return llvm::all_of(expr.children, [](const auto &child) { return ReadsLowBitsOnly(*child); });
        }

        uint32_t ProofBudgetScale(uint32_t tree_size, const CobraPassOptions &options) {
            constexpr uint32_t kNodesPerBudget = 8;
            return std::min(std::max(1U, options.max_budget_scale), std::max(1U, tree_size / kNodesPerBudget));
        }

        uint32_t ProofBudgetScale(const MBACandidate &cand, const CobraPassOptions &options) {
            return ProofBudgetScale(static_cast< uint32_t >(cand.tree_size), options);
        }

        // Prove `proposal` equal to the tree of `cand` on the bits its readers
        // look at. `cand` need not be the candidate the rewrite was found for:
        // any candidate with the same key has the same tree, width, demanded
        // bits and variable count, which is everything the proof reads, and the
        // rewrite names its variables by position. Returns the rewrite marked
        // verified, or null when the proof fails or cannot be had.
#ifdef COBRA_HAS_Z3
        struct ProductVariable
        {
            uint32_t var    = 0;
            uint64_t factor = 0; // the odd `p`
        };
        std::vector< ProductVariable > ProductVariables(const Expr &e, size_t vars);
        std::unique_ptr< Expr >
        OverProducts(const Expr &e, const std::vector< ProductVariable > &changed, uint32_t bitwidth);
#endif

        OutcomeCache::Entry VerifyCandidate(
            const MBACandidate &cand, const CandidateOutcome &proposal,
            const CobraPassOptions &options, CobraStatistics &stats, bool *unknown = nullptr
        ) {
            const auto since = [](std::chrono::steady_clock::time_point begin) {
                return static_cast< uint64_t >(
                    std::chrono::duration_cast< std::chrono::nanoseconds >(
                        std::chrono::steady_clock::now() - begin
                    )
                        .count()
                );
            };
            const Expr *ast       = cand.expr.get();
            const auto &positions = proposal.real_var_positions;

            // A rewrite the boolean reading found stands on merges of
            // conditions and on a search over a tree that is not the one it
            // replaces: it must never be accepted on an `unknown` solver result.
            // Exact proofs (exhaustive enumeration and `ProveEqualByRingNormalForm`)
            // prove the full restored identity `*original == *rewritten` identically
            // to the solver and are 100% sound.
            const bool forbid_unknown = proposal.boolean_reading;
            if (forbid_unknown && (!options.z3_verify || ast == nullptr)) {
                ++NumSkippedUnsupported;
                return nullptr;
            }

            // Proved outright where the inputs can be walked, on the bits the
            // rewrite was found for. When `demanded_mask` is a contiguous low mask
            // `(1 << k) - 1` and both sides only read low bits (`ReadsLowBitsOnly`),
            // prove directly at width `k` without wrapping in `& mask` at 64 bits.
            bool proved           = false;
            bool accepted_unknown = false;
            uint32_t proof_bw     = cand.bitwidth;
            bool narrowed_proof   = false;
            if (ast != nullptr) {
                auto rewritten = CloneExpr(*proposal.expr);
                if (!positions.empty()) {
                    RemapVarIndices(*rewritten, positions);
                }
                auto original = CloneExpr(*ast);
                if (cand.demanded_mask != Bitmask(cand.bitwidth)) {
                    const uint32_t low_bits = static_cast< uint32_t >(std::popcount(cand.demanded_mask));
                    if (low_bits >= 1 && low_bits < cand.bitwidth && cand.demanded_mask == Bitmask(low_bits)
                        && ReadsLowBitsOnly(*original) && ReadsLowBitsOnly(*rewritten))
                    {
                        proof_bw       = low_bits;
                        narrowed_proof = true;
                    } else {
                        original =
                            Expr::BitwiseAnd(std::move(original), Expr::Constant(cand.demanded_mask));
                        rewritten =
                            Expr::BitwiseAnd(std::move(rewritten), Expr::Constant(cand.demanded_mask));
                    }
                }
                const auto enumeration_begin = std::chrono::steady_clock::now();
                const auto decided           = DecideByEnumeration(
                    *original, *rewritten, static_cast< uint32_t >(cand.var_names.size()),
                    proof_bw
                );
                stats.enumeration_nanoseconds += since(enumeration_begin);
                if (decided.has_value()) {
                    CountVerification([&](VerificationCounters &counters) {
                        ++(*decided ? counters.proved_by_enumeration
                                    : counters.refuted_by_enumeration);
                    });
                }
                if (decided.has_value() && !*decided) {
                    ++NumSkippedUnsupported;
                    LLVM_DEBUG(
                        llvm::dbgs() << "CoBRA: skipping — the rewrite differs from the tree on "
                                        "an input\n"
                    );
                    return nullptr;
                }
                proved = decided.has_value();

                // Fast concrete counterexample screen before ring proving or Bitwuzla:
                // any single concrete witness where `EvalExpr(original) != EvalExpr(rewritten)`
                // is an exact mathematical refutation in ~10 microseconds, avoiding wasted
                // solver SAT/UNKNOWN calls on false proposals.
                if (!proved) {
                    const uint32_t nvars = static_cast< uint32_t >(cand.var_names.size());
                    const uint64_t mask  = Bitmask(proof_bw);
                    const uint64_t msb   = proof_bw > 0 ? (uint64_t{ 1 } << (proof_bw - 1)) : 0;
                    const uint64_t kVals[] = {
                        0, 1, 2, mask, mask - 1, msb, msb - 1,
                        uint64_t{ 0x5555555555555555ULL } & mask,
                        uint64_t{ 0xAAAAAAAAAAAAAAAAULL } & mask,
                        uint64_t{ 0xFFFFFFFFULL } & mask,
                        uint64_t{ 0x80000000ULL } & mask
                    };
                    // Extract AST constants (and their negations/neighbours) so narrow
                    // equality traps like `((x - C) | (C - x)) >> 63` are refuted concretely
                    // in microseconds instead of timing out in Bitwuzla.
                    llvm::SmallVector< uint64_t, 32 > ast_vals;
                    {
                        llvm::SmallVector< const Expr *, 64 > work{ original.get() };
                        size_t visited = 0;
                        while (!work.empty() && ast_vals.size() < 24 && visited < 256) {
                            const Expr *cur = work.pop_back_val();
                            ++visited;
                            if (cur->kind == Expr::Kind::kConstant) {
                                const uint64_t c = cur->constant_val & mask;
                                const uint64_t nc = (~c + 1) & mask;
                                for (const uint64_t cand_v : { c, nc, (c - 1) & mask, (c + 1) & mask }) {
                                    if (ast_vals.size() < 24 && !llvm::is_contained(ast_vals, cand_v)) {
                                        ast_vals.push_back(cand_v);
                                    }
                                }
                            }
                            for (const auto &child : cur->children) {
                                work.push_back(child.get());
                            }
                        }
                    }
                    uint64_t rng = 0x9E3779B97F4A7C15ULL ^ (static_cast< uint64_t >(proof_bw) << 48)
                        ^ cand.fingerprint.structure;
                    const auto next = [&] {
                        rng ^= rng << 13;
                        rng ^= rng >> 7;
                        rng ^= rng << 17;
                        return rng;
                    };
                    std::vector< uint64_t > vals(nvars, 0);
                    const unsigned total_rounds = 64 + static_cast< unsigned >(ast_vals.size());
                    for (unsigned round = 0; round < total_rounds; ++round) {
                        if (round < ast_vals.size()) {
                            const uint64_t c = ast_vals[round];
                            for (uint32_t v = 0; v < nvars; ++v) {
                                vals[v] = c;
                            }
                        } else if (round - ast_vals.size() < 16) {
                            const unsigned r = round - static_cast< unsigned >(ast_vals.size());
                            // Boundary & pairwise-correlated inputs (v_i == v_j, v_i == -v_j, v_i == v_j + 1)
                            const uint64_t base = kVals[r % 11];
                            for (uint32_t v = 0; v < nvars; ++v) {
                                if (r < 8) {
                                    vals[v] = (base + (r & 1 ? v : 0)) & mask;
                                } else if (r < 12) {
                                    vals[v] = ((v & 1) ? (~base + 1) : base) & mask;
                                } else {
                                    vals[v] = kVals[next() % 11];
                                }
                            }
                        } else if (round - ast_vals.size() < 32 && nvars >= 2) {
                            const unsigned r = round - static_cast< unsigned >(ast_vals.size());
                            const uint64_t x = next() & mask;
                            for (uint32_t v = 0; v < nvars; ++v) {
                                vals[v] = (v == (r % nvars) ? x : (r & 1 ? (x + 1) : x)) & mask;
                            }
                        } else {
                            for (uint32_t v = 0; v < nvars; ++v) {
                                vals[v] = next() & mask;
                            }
                        }
                        if (EvalExpr(*original, vals, proof_bw) != EvalExpr(*rewritten, vals, proof_bw)) {
                            ++NumSkippedUnsupported;
                            CountVerification([](VerificationCounters &counters) {
                                ++counters.refuted_by_enumeration;
                            });
                            return nullptr;
                        }
                    }
                }

                // Pre-normalize unconditionally equivalent RCR-1 carry-select subexpressions
                // before algebraic ring proof / SMT solving: eliminates 64-bit carry `icmp`
                // timeouts while preserving exact mathematical equivalence on every input.
                if (ContainsComparison(*original)) {
                    if (auto norm = RewriteExactRcr1(*original, proof_bw)) {
                        original = std::move(norm);
                    }
                }
                if (ContainsComparison(*rewritten)) {
                    if (auto norm = RewriteExactRcr1(*rewritten, proof_bw)) {
                        rewritten = std::move(norm);
                    }
                }

                // Then by algebra, before any solver: a normal form over the ring
                // settles in microseconds what bit-blasting a multiplier cannot in
                // seconds (see `ProveEqualByRingNormalForm`). It only ever proves,
                // so what it does not settle goes on to the solver as before.
                if (!proved) {
                    const auto ring_begin = std::chrono::steady_clock::now();
                    ++stats.ring_attempted;
                    proved = ProveEqualByRingNormalForm(*original, *rewritten, proof_bw);
                    if (proved && !narrowed_proof && !RingProofSurvivesSampling(*original, *rewritten, cand)) {
                        proved = false;
                    }
                    stats.ring_nanoseconds += since(ring_begin);
                    stats.ring_proved += proved ? 1 : 0;
                }
            }

#ifdef COBRA_HAS_Z3
            if (options.z3_verify && !proved) {
                if (ast == nullptr) {
                    ++NumSkippedUnsupported;
                    LLVM_DEBUG(
                        llvm::dbgs() << "CoBRA: skipping — Z3 verification requested but "
                                        "candidate AST is unavailable\n"
                    );
                    return nullptr;
                }

                auto z3_expr = CloneExpr(*proposal.expr);
                if (!positions.empty()) {
                    RemapVarIndices(*z3_expr, positions);
                }

                // A rewrite found for the demanded bits is proved on those:
                // either directly at narrowed width `proof_bw` or masked to `demanded_mask`.
                auto proved_ast = CloneExpr(*ast);
                if (cand.demanded_mask != Bitmask(cand.bitwidth) && !narrowed_proof) {
                    proved_ast =
                        Expr::BitwiseAnd(std::move(proved_ast), Expr::Constant(cand.demanded_mask));
                    z3_expr =
                        Expr::BitwiseAnd(std::move(z3_expr), Expr::Constant(cand.demanded_mask));
                }
                if (ContainsComparison(*proved_ast)) {
                    if (auto norm = RewriteExactRcr1(*proved_ast, proof_bw)) {
                        proved_ast = std::move(norm);
                    }
                }
                if (ContainsComparison(*z3_expr)) {
                    if (auto norm = RewriteExactRcr1(*z3_expr, proof_bw)) {
                        z3_expr = std::move(norm);
                    }
                }
                auto settings = options.z3_settings;
                settings.timeout_ms *= ProofBudgetScale(cand, options);

                // Up-front bijective change-of-variable over odd constant products (`w = x * p`):
                // when a variable appears only in constant products with an odd factor `p`,
                // substituting `w = x * p` is a bijection on Z/2^w (preserving BOTH UNSAT and SAT)
                // and eliminates wide multipliers BEFORE Bitwuzla ever runs!
                const Expr *ask_lhs = proved_ast.get();
                const Expr *ask_rhs = z3_expr.get();
                std::unique_ptr< Expr > over_lhs;
                std::unique_ptr< Expr > over_rhs;
                bool tried_over_products = false;
                if (options.constant_product_reading != ConstantProductReading::kLinear) {
                    const auto both    = Expr::BitwiseXor(CloneExpr(*proved_ast), CloneExpr(*z3_expr));
                    const auto changed = ProductVariables(*both, cand.var_names.size());
                    if (!changed.empty()) {
                        over_lhs            = OverProducts(*proved_ast, changed, proof_bw);
                        over_rhs            = OverProducts(*z3_expr, changed, proof_bw);
                        tried_over_products = true;
                        {
                            const auto ring_begin = std::chrono::steady_clock::now();
                            ++stats.ring_attempted;
                            if (ProveEqualByRingNormalForm(*over_lhs, *over_rhs, proof_bw)) {
                                stats.ring_nanoseconds += since(ring_begin);
                                ++stats.ring_proved;
                                proved = true;
                            } else {
                                stats.ring_nanoseconds += since(ring_begin);
                            }
                        }
                        ask_lhs = over_lhs.get();
                        ask_rhs = over_rhs.get();
                    }
                }
                if (proved) {
                    return std::make_shared< const CandidateOutcome >(CandidateOutcome{
                        .expr               = CloneExpr(*proposal.expr),
                        .real_vars          = proposal.real_vars,
                        .real_var_positions = proposal.real_var_positions,
                        .accepted_unknown   = false,
                        .verified           = true,
                        .boolean_reading    = proposal.boolean_reading,
                        .affine_reading     = proposal.affine_reading });
                }

                const auto solver_begin = std::chrono::steady_clock::now();
                auto z3_result          = VerifyExprsWithStrategy(
                    *ask_lhs, *ask_rhs, cand.var_names, proof_bw, settings
                );
                // If the bijective product transform came back UNKNOWN, fall back to the original
                // form with a capped remaining budget (never doubling timeouts).
                if (z3_result.unknown && tried_over_products) {
                    const auto spent_ms = static_cast< uint32_t >(
                        std::chrono::duration_cast< std::chrono::milliseconds >(
                            std::chrono::steady_clock::now() - solver_begin
                        )
                            .count()
                    );
                    if (settings.timeout_ms == 0 || spent_ms + 20 < settings.timeout_ms) {
                        auto fallback_settings = settings;
                        if (settings.timeout_ms > 0) {
                            fallback_settings.timeout_ms = settings.timeout_ms - spent_ms;
                        }
                        auto orig_res = VerifyExprsWithStrategy(
                            *proved_ast, *z3_expr, cand.var_names, proof_bw, fallback_settings
                        );
                        if (!orig_res.unknown) {
                            z3_result = orig_res;
                        }
                    }
                }
                const uint64_t solving = since(solver_begin);
                ++stats.solver_calls;
                stats.solver_nanoseconds += solving;
                (z3_result.unknown        ? stats.solver_unknown_nanoseconds
                 : z3_result.equivalent ? stats.solver_proved_nanoseconds
                                        : stats.solver_refuted_nanoseconds) += solving;

                // A solver that ran out of time has proved nothing. A host may
                // still choose to take its silence for a yes, and for a tree of
                // ring operations that is a bet with the probes behind it: the
                // rewrite already agrees with the tree on the Boolean cube and
                // at random points, which two different polynomials almost
                // never do. Over a comparison the probes are no evidence at all
                // (see above) - they sit on one side of it, and a rewrite that
                // replaced the comparison by the side they saw passes every one
                // of them. There the proof is the only check there is, so an
                // unknown answer declines the candidate whatever the mode: taken
                // as a yes, it folded the `icmp ult` behind an obfuscated
                // conditional jump to true and the jump's displacement to a constant.
                //
                // The same holds for a comparison the rewrite introduces, and
                // the bet needs the Boolean cube actually checked: a rewrite
                // found by full-width random points alone (the leaf identities)
                // never was. So an unknown answer is taken for a yes only when
                // neither side compares and the rewrite matches the tree's
                // signature on every Boolean input.
                const auto cube_agrees = [&] {
                    const auto variables = static_cast< uint32_t >(cand.var_names.size());
                    if (variables > 20) {
                        return false;
                    }
                    const auto &sig = EnsureSignature(cand);
                    if (sig.size() != (size_t{ 1 } << variables)) {
                        return false;
                    }
                    std::vector< uint64_t > values(variables);
                    for (size_t input = 0; input < sig.size(); ++input) {
                        for (uint32_t v = 0; v < variables; ++v) {
                            values[v] = (input >> v) & 1;
                        }
                        if (EvalExpr(*z3_expr, values, cand.bitwidth)
                            != (sig[input] & cand.demanded_mask & Bitmask(cand.bitwidth)))
                        {
                            return false;
                        }
                    }
                    return true;
                };
                const bool declined_comparison = z3_result.equivalent && z3_result.unknown
                    && (ContainsComparison(*ast) || ContainsComparison(*z3_expr) || !cube_agrees());
                CountVerification([&](VerificationCounters &counters) {
                    if (!z3_result.unknown) {
                        ++(z3_result.equivalent ? counters.proved_by_solver
                                                : counters.refuted_by_solver);
                    } else if (z3_result.equivalent && !declined_comparison) {
                        ++counters.unknown_accepted;
                        counters.unknown_accepted_timeouts += z3_result.timed_out ? 1 : 0;
                    } else {
                        ++counters.unknown_declined;
                    }
                });
                accepted_unknown = z3_result.unknown && z3_result.equivalent;
                if (unknown != nullptr) {
                    *unknown = z3_result.unknown;
                }
                if (forbid_unknown && z3_result.unknown) {
                    ++NumSkippedUnsupported;
                    LLVM_DEBUG(
                        llvm::dbgs() << "CoBRA: skipping — a boolean reading needs a proof and the "
                                        "solver returned unknown\n"
                    );
                    return nullptr;
                }
                if (declined_comparison) {
                    ++NumSkippedUnsupported;
                    LLVM_DEBUG(
                        llvm::dbgs() << "CoBRA: skipping — a comparison needs a proof and Z3 "
                                        "returned unknown\n"
                    );
                    return nullptr;
                }
                if (!z3_result.equivalent) {
                    ++NumSkippedUnsupported;
                    LLVM_DEBUG(
                        llvm::dbgs() << "CoBRA: skipping — Z3 verification failed: "
                                     << z3_result.counterexample << "\n"
                    );
                    return nullptr;
                }
            }
#else
            if (options.z3_verify && !proved) {
                ++NumSkippedUnsupported;
                LLVM_DEBUG(
                    llvm::dbgs() << "CoBRA: skipping — built without Z3 support but Z3 "
                                    "verification requested\n"
                );
                return nullptr;
            }
#endif

            return std::make_shared< const CandidateOutcome >(CandidateOutcome{
                .expr               = CloneExpr(*proposal.expr),
                .real_vars          = proposal.real_vars,
                .real_var_positions = proposal.real_var_positions,
                .accepted_unknown   = accepted_unknown,
                .verified           = true,
                .boolean_reading    = proposal.boolean_reading,
                .affine_reading     = proposal.affine_reading });
        }

        // `VerifyCandidate`, and when the rewrite it was asked about came from the
        // reading of the tree's conditions and the solver did not prove it, the
        // ordinary reading of the same tree, proposed and proved in its place.
        //
        // A tree that compares is read with its conditions as variables first
        // (`ProposeRewriteAsRead`), and when that reading answers the ordinary
        // search is never asked. The answer is the right one, but it is proved
        // with the conditions put back over the values they compare, which can be
        // far harder for the solver than the same rewrite found by the ordinary
        // search: a step `x <s 0 ? -(-x * k) : x * k` masked to 32 bits read
        // either way is `x * k`, and the proof of the reading's rewrite outlived
        // five seconds where the ordinary one is immediate. An unproved answer was
        // the candidate's last word, and the tree stayed as written. The ordinary
        // rewrite is proved as any other is; nothing is taken without its proof.
        //
        // Returns the proved rewrite - the one asked about, or the ordinary one,
        // whose `boolean_reading` says which - or null. `unknown` is the first
        // proof's: an unfinished proof of the reading is not turned into a
        // refutation by a refuted ordinary rewrite.
        OutcomeCache::Entry VerifyCandidateOrOrdinary(
            const MBACandidate &cand, const CandidateOutcome &proposal,
            const CobraPassOptions &options, CobraStatistics &stats, bool *unknown = nullptr
        ) {
            using Clock = std::chrono::steady_clock;
            const auto start_tp = Clock::now();
            const uint32_t scale = ProofBudgetScale(cand, options);
            const uint64_t total_budget_ms =
                options.z3_settings.timeout_ms > 0
                ? static_cast< uint64_t >(options.z3_settings.timeout_ms) * scale
                : 0ULL;
            auto remaining_options = [&](const CobraPassOptions &base) -> std::optional< CobraPassOptions > {
                if (total_budget_ms == 0) {
                    return base;
                }
                const auto elapsed_ms = static_cast< uint64_t >(
                    std::chrono::duration_cast< std::chrono::milliseconds >(Clock::now() - start_tp).count()
                );
                if (elapsed_ms + 20 >= total_budget_ms) {
                    return std::nullopt;
                }
                CobraPassOptions capped = base;
                const uint64_t rem_ms   = total_budget_ms - elapsed_ms;
                capped.z3_settings.timeout_ms =
                    static_cast< uint32_t >(std::max< uint64_t >(1, rem_ms / scale));
                return capped;
            };

            auto verified = VerifyCandidate(cand, proposal, options, stats, unknown);
            // An affine reading the proof turned down was the probes' guess: the
            // tree goes to the readings it was read ahead of, and what they
            // propose is proved in its place.
            if (verified == nullptr && proposal.affine_reading && !(unknown != nullptr && *unknown)) {
                auto capped = remaining_options(options);
                if (!capped) {
                    return nullptr;
                }
                capped->affine_reading = false;
                auto verdict           = SolveVerdict::kUnsolved;
                auto other             = ProposeRewrite(cand, *capped, verdict, stats, false);
                if (other == nullptr) {
                    return nullptr;
                }
                return other->verified ? other : VerifyCandidateOrOrdinary(cand, *other, *capped, stats, unknown);
            }
            if (verified != nullptr || !proposal.boolean_reading
                || IsBooleanCutLimit(cand.node_limit))
            {
                return verified;
            }
            auto capped = remaining_options(options);
            if (!capped) {
                return nullptr;
            }
            auto verdict  = SolveVerdict::kUnsolved;
            auto ordinary = ProposeOrdinaryRewrite(cand, *capped, verdict, stats);
            if (ordinary == nullptr || ordinary->boolean_reading) {
                return nullptr;
            }
            if (ordinary->expr != nullptr && proposal.expr != nullptr && ordinary->real_var_positions.empty()
                && proposal.real_var_positions.empty()
                && ExprStructurallyEqual(*ordinary->expr, *proposal.expr))
            {
                return nullptr;
            }
            auto proved = VerifyCandidate(cand, *ordinary, *capped, stats);
            if (proved != nullptr && unknown != nullptr) {
                *unknown = false;
            }
            return proved;
        }

        // The width at which `cand`'s root can be read as a narrower problem,
        // with how the root is recovered from those bits - or nothing, when it
        // cannot.
        //
        // An obfuscator that writes a sign extension as `zext(x ^ m) ^ sext(m)`
        // leaves an expression no single-width reading can fold: the two halves
        // live at different widths, so neither LLVM's folds nor the semilinear
        // synthesis ever presents them a common root, and the 64-bit tree
        // stands as written. The same tree read at 32 bits is `(m ^ x) ^ m`,
        // which cancels to `x` at once, and the 64-bit value is the sign
        // extension of that.
        //
        // So the question is whether the root is an extension of its own low
        // bits, and it is **proved**, not assumed: the claim is written as an
        // identity over the tree's own expression -
        //
        //     zero: E == E & low         sign: E == ((E & low) ^ H) - H
        //
        // with `H` the top bit of the slice - and handed to the same proof
        // machinery a rewrite is. LLVM's value tracking cannot answer it here,
        // and that is the whole difficulty: it reads the two sides of the `xor`
        // independently, and `zext i32` alone leaves 32 sign bits where the
        // claim needs 33. The relation between the two sides is what makes the
        // root a sign extension, and only something that reasons over the whole
        // expression can see it.
        //
        // Probes pick the reading: a root that is not an extension of its low
        // bits says so on one of the first inputs. The proof waits
        // (`ProveExtensionClaim`): it used to be asked of every root the probes
        // let through, and nearly every such root is an extension - measured
        // over a replayed function, 695 of 715 proofs succeeded, at a quarter
        // of the pass's time - while a rewrite of the slice is rare. So the
        // claim travels with the slice (`ExtensionClaim`) and is proved only
        // once a rewrite of it fits the budget.
        //
        // `reading`, when given, is another collection of the same root that
        // reads more of it exactly - the boolean cut, which takes in the narrow
        // comparisons every other collection keeps as leaves. The widths are
        // still the ones `cand` crosses, and the probes and the claim are about
        // `reading`'s expression: a `select` on a narrow comparison is a free
        // leaf to `cand`, and with it free the root is the extension of
        // nothing, while read through its condition it may be.
        std::optional< std::pair< uint32_t, SliceExtension > > SliceToRead(
            const MBACandidate &cand, const CobraPassOptions &options, CobraStatistics & /*stats*/,
            const MBACandidate *reading = nullptr
        ) {
            const MBACandidate &model = reading != nullptr ? *reading : cand;
            // Without an expression there is nothing to prove the claim over,
            // and without a solver nothing to prove it with: the probes are
            // evidence, not a proof, and a slice rewritten on them alone would
            // be a guess about every bit above the slice.
            if (model.expr == nullptr || !options.z3_verify || model.bitwidth != cand.bitwidth) {
                return std::nullopt;
            }
            const auto widths = SliceWidthsOf(cand);
            if (widths.empty()) {
                return std::nullopt;
            }

            const uint32_t bw   = model.bitwidth;
            const uint64_t mask = Bitmask(bw);
            const auto variables = static_cast< uint32_t >(model.var_names.size());

            // Both readings of every candidate width, narrowest and zero
            // extension first: the narrowest slice is the smallest problem, and
            // a zero extension is the cheaper cast of the two.
            llvm::SmallVector< std::pair< uint32_t, SliceExtension >, 8 > hypotheses;
            for (const uint32_t width : widths) {
                hypotheses.push_back({ width, SliceExtension::kZero });
                hypotheses.push_back({ width, SliceExtension::kSign });
            }

            // The shape itself, on one value: what the claim says about the
            // bits above the slice.
            const auto holds = [&](uint64_t value, uint32_t width, SliceExtension extension) {
                const uint64_t low = Bitmask(width);
                if (extension == SliceExtension::kZero) {
                    return (value & ~low & mask) == 0;
                }
                const uint64_t sign = uint64_t{ 1 } << (width - 1);
                return value == ((((value & low) ^ sign) - sign) & mask);
            };

            // Random and boundary inputs, as the ring check uses: a sign
            // extension is decided by the top bit of the slice, so the values
            // that have it set and clear are the ones that decide.
            uint64_t state  = 0x9E3779B97F4A7C15ULL ^ model.fingerprint.structure;
            const auto next = [&] {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                return state;
            };
            static const uint64_t kBoundary[] = { 0,
                                                  1,
                                                  ~uint64_t{ 0 },
                                                  uint64_t{ 1 } << 63,
                                                  (uint64_t{ 1 } << 63) - 1,
                                                  uint64_t{ 1 } << 31,
                                                  (uint64_t{ 1 } << 31) - 1,
                                                  uint64_t{ 1 } << 15 };
            std::vector< uint64_t > values(variables);
            constexpr unsigned kProbeRounds = 64;
            for (unsigned round = 0; round < kProbeRounds && !hypotheses.empty(); ++round) {
                for (auto &value : values) {
                    value = (round < 16 ? kBoundary[next() % 8] : next()) & mask;
                }
                const uint64_t value = EvalExpr(*model.expr, values, bw);
                llvm::erase_if(hypotheses, [&](const std::pair< uint32_t, SliceExtension > &one) {
                    return !holds(value, one.first, one.second);
                });
            }

            if (hypotheses.empty()) {
                return std::nullopt;
            }
            return hypotheses.front();
        }

        enum class ClaimVerdict : uint8_t { kProved, kRefuted, kUnknown };

        // Prove that `claim.expr` is the `extension` of its low `width` bits -
        //
        //     zero: E == E & low         sign: E == ((E & low) ^ H) - H
        //
        // with `H` the top bit of the slice - by running every input where
        // there are few enough of them, and with the solver otherwise. An
        // unknown is not a yes here, whatever the host's mode says: the bits
        // above the slice are not probed by the slice's signature, so there is
        // nothing behind the bet, and a slice taken on silence would replace
        // the root by a different value.
        ClaimVerdict ProveExtensionClaim(
            const ExtensionClaim &claim, uint32_t width, SliceExtension extension,
            const CobraPassOptions &options, CobraStatistics &stats
        ) {
            const uint32_t bw   = claim.bitwidth;
            const uint64_t mask = Bitmask(bw);
            const uint64_t low  = Bitmask(width);
            const uint64_t sign = uint64_t{ 1 } << (width - 1);
            auto sliced  = Expr::BitwiseAnd(CloneExpr(*claim.expr), Expr::Constant(low));
            auto claimed = extension == SliceExtension::kZero
                ? std::move(sliced)
                : Expr::Add(
                      Expr::BitwiseXor(std::move(sliced), Expr::Constant(sign)),
                      Expr::Constant((~sign + 1) & mask)
                  );
            ++stats.slice_asked;
            if (const auto decided = DecideByEnumeration(*claim.expr, *claimed, claim.vars, bw))
            {
                ++(*decided ? stats.slice_proved : stats.slice_refuted);
                return *decided ? ClaimVerdict::kProved : ClaimVerdict::kRefuted;
            }
            if (ProveEqualByRingNormalForm(*claim.expr, *claimed, bw)) {
                ++stats.slice_proved;
                return ClaimVerdict::kProved;
            }
#ifdef COBRA_HAS_Z3
            auto settings = options.z3_settings;
            settings.timeout_ms *= ProofBudgetScale(claim.tree_size, options);
            std::vector< std::string > names;
            for (uint32_t index = 0; index < claim.vars; ++index) {
                names.push_back("v" + std::to_string(index));
            }
            const auto result =
                VerifyExprsWithStrategy(*claim.expr, *claimed, names, bw, settings);
            if (result.unknown) {
                ++stats.slice_unknown;
                return ClaimVerdict::kUnknown;
            }
            ++(result.equivalent ? stats.slice_proved : stats.slice_refuted);
            return result.equivalent ? ClaimVerdict::kProved : ClaimVerdict::kRefuted;
#else
            (void) options;
            ++stats.slice_unknown;
            return ClaimVerdict::kUnknown;
#endif
        }

        // How many instructions `ReconstructIr` emits for `expr` at the least.
        // It builds one per operator that reads a variable - an operator over
        // constants alone is folded by the builder - plus the extension of
        // every comparison and a cast for every use of a leaf held at another
        // width; freezing leaves can only add to that. So a rewrite whose count
        // reaches the candidate's budget is one the loop will turn down, and
        // proving it ahead of the loop would be wasted.
        uint32_t MinimumInstructions(
            const Expr &expr, const std::vector< uint32_t > &positions,
            const std::vector< bool > &leaf_needs_cast, bool &reads_variable
        ) {
            if (expr.kind == Expr::Kind::kVariable) {
                reads_variable      = true;
                const uint32_t leaf = positions.empty() ? expr.var_index
                                                        : positions[expr.var_index];
                return leaf < leaf_needs_cast.size() && leaf_needs_cast[leaf] ? 1 : 0;
            }
            reads_variable = false;
            uint32_t count = 0;
            for (const auto &child : expr.children) {
                bool child_reads = false;
                count += MinimumInstructions(*child, positions, leaf_needs_cast, child_reads);
                reads_variable = reads_variable || child_reads;
            }
            if (expr.children.empty() || !reads_variable) {
                return count;
            }
            const bool comparison = expr.kind == Expr::Kind::kCmpEq
                || expr.kind == Expr::Kind::kCmpUlt || expr.kind == Expr::Kind::kCmpSlt;
            return count + (comparison ? 2 : 1);
        }

        // ---- solving ahead of the loop ------------------------------------
        //
        // What a candidate's search and proof produce depends on nothing but
        // the candidate as it was collected - its tree, signature, width,
        // demanded bits and variable count, which is what the outcome cache
        // keys it on - and on the options. Only building a rewrite into the IR
        // and committing it has to follow the loop's order, because each
        // rewrite changes what the next one is built into. So candidates are
        // solved on worker threads as soon as they are queued, in the order the
        // loop will reach them, and each answer goes into the outcome cache
        // under the candidate's key: the answer the loop would have computed
        // itself, so the loop commits the same rewrites it always did.
        //
        // A worker proves a rewrite before anyone knows whether it fits the
        // instruction budget, which the loop only learns by building it. A
        // rewrite that plainly cannot fit is left unproved, as the loop leaves
        // it; one that might is proved, and a wasted proof costs a worker's
        // time instead of the loop's.
        //
        // The one answer that depends on more than the candidate is a proof the
        // solver could not finish within its budget. A worker has the same
        // budget and a core of its own, so its "unknown" is taken as the loop's
        // would have been.
        //
        // `COBRA_THREADS` sets the number of workers; 0 solves everything in
        // the loop, as the pass used to.
        // Whether a phi is carried by a loop: one of its own incoming edges comes from a
        // block it dominates, which is what a back edge is.
        //
        // Asked of the dominator tree the pass already builds rather than of `LoopInfo`,
        // so it costs nothing extra.
        bool IsLoopCarriedPhi(const llvm::PHINode *phi, const llvm::DominatorTree &dominators) {
            if (phi == nullptr) {
                return false;
            }
            for (const auto *incoming : phi->blocks()) {
                // Every block dominates an unreachable one, which is no back edge.
                if (dominators.isReachableFromEntry(incoming)
                    && dominators.dominates(phi->getParent(), incoming))
                {
                    return true;
                }
            }
            return false;
        }

        // Whether this candidate's tree involves a value that stands for a different thing
        // on every iteration of a loop.
        //
        // The collection looks through phis, handing on one arm, so a loop-carried phi can
        // sit inside the tree or be one of its leaves. Either way the expression the
        // candidate describes is not one expression: the search is being asked to find a
        // closed form for a value that has none.
        bool TouchesLoopCarriedPhi(const MBACandidate &cand, const llvm::DominatorTree &dominators) {
            for (const auto *instruction : cand.tree) {
                if (IsLoopCarriedPhi(llvm::dyn_cast_or_null< llvm::PHINode >(instruction), dominators)) {
                    return true;
                }
            }
            for (const auto *leaf : cand.leaf_values) {
                if (IsLoopCarriedPhi(llvm::dyn_cast_or_null< llvm::PHINode >(leaf), dominators)) {
                    return true;
                }
            }
            return false;
        }

        // Drops the poison-generating flags and metadata of every reader the
        // rewrite of `replaced` may have changed - what LLVM's BDCE does in
        // `clearAssumptionsOfUsers`, and for the same reason.
        //
        // The rewrite is proved equal to the tree on the bits its readers
        // demand, and demanded bits are worked out ignoring `nuw`/`nsw`,
        // `exact`, `or disjoint`, `trunc nuw`/`nsw` and `zext nneg`: `or
        // disjoint %r, 256` does not demand bit 8 of `%r`, yet it is poison if
        // that bit is set. A rewrite that differs from the tree only on bits
        // nobody demands can therefore turn such a reader into poison where
        // the original was defined. Every reader is cleared, and so is every
        // reader of a reader that does not demand all of its own bits - only
        // through those can a changed bit travel on.
        //
        // `readers` are the root's readers as they were before the rewrite was
        // put in: not the replacement's, which may be a constant read all over
        // the module or a value the rest of the function already used.
        uint64_t DropAssumptionsOfReaders(
            llvm::ArrayRef< llvm::Instruction * > readers, DemandedBitsOracle &demanded
        ) {
            uint64_t dropped = 0;
            llvm::SmallPtrSet< llvm::Instruction *, 16 > visited;
            llvm::SmallVector< llvm::Instruction *, 16 > work;
            for (llvm::Instruction *reader : readers) {
                if (visited.insert(reader).second) {
                    work.push_back(reader);
                }
            }
            while (!work.empty()) {
                llvm::Instruction *reader = work.pop_back_val();
                if (reader->hasPoisonGeneratingAnnotations()) {
                    reader->dropPoisonGeneratingAnnotations();
                    ++dropped;
                }
                // Only an integer reader that some of its own bits go unread
                // in can pass a changed bit on; a wider-than-64-bit one is
                // followed too, since the oracle does not answer for it.
                auto *type = llvm::dyn_cast< llvm::IntegerType >(reader->getType());
                if (type == nullptr) {
                    continue;
                }
                if (type->getBitWidth() <= 64
                    && demanded.MaskOf(reader) == Bitmask(type->getBitWidth()))
                {
                    continue;
                }
                for (llvm::User *user : reader->users()) {
                    if (auto *next = llvm::dyn_cast< llvm::Instruction >(user);
                        next != nullptr && visited.insert(next).second)
                    {
                        work.push_back(next);
                    }
                }
            }
            return dropped;
        }

        class Speculation
        {
          public:
            static Speculation &Instance() {
                // Never destroyed: see `Drain`.
                static auto *instance = new Speculation(ThreadCount());
                return *instance;
            }

            bool Enabled() const { return !workers_.empty(); }

            // A run of the pass, for telling its tasks from another run's: the
            // pass can run on several functions at once, and every run shares
            // the workers.
            uint64_t BeginRun() {
                const std::lock_guard< std::mutex > lock(mutex_);
                const uint64_t run = ++last_run_;
                running_by_run_[run] = 0;
                cancel_by_run_[run]  = std::make_shared< std::atomic< bool > >(false);
                return run;
            }

            // False when `key` is being solved already.
            bool Submit(
                const std::string &key, const MBACandidate &cand, const CobraPassOptions &options,
                uint32_t budget, uint64_t run
            ) {
                std::shared_ptr< std::atomic< bool > > run_cancel;
                {
                    const std::lock_guard< std::mutex > lock(mutex_);
                    if (by_key_.contains(key)) {
                        return false;
                    }
                    if (auto it = cancel_by_run_.find(run); it != cancel_by_run_.end()) {
                        run_cancel = it->second;
                    }
                }
                auto task      = std::make_shared< Task >();
                task->key      = key;
                task->run      = run;
                task->options  = options;
                task->budget   = budget;
                task->cancelled = std::move(run_cancel);
                // Only what the search and the proof read: no IR. The evaluator
                // is copied, which is what makes it safe to run on another
                // thread (see the contract in Evaluator.h).
                task->input.root          = nullptr;
                task->input.var_names     = cand.var_names;
                task->input.sig           = cand.sig;
                task->input.bitwidth      = cand.bitwidth;
                task->input.expr          = cand.expr ? CloneExpr(*cand.expr) : nullptr;
                task->input.evaluator     = cand.evaluator;
                task->input.demanded_mask = cand.demanded_mask;
                // How the tree reads each leaf. Facts, not IR: a candidate the
                // search phrases over a leaf has to be phrased the same way
                // here as on the loop (`LeafExpr`), or the worker answers a
                // different question and its answer is the one the cache keeps.
                task->input.leaf_bits     = cand.leaf_bits;
                task->input.leaf_widths   = cand.leaf_widths;
                task->input.holds_comparison = cand.holds_comparison;
                task->input.comparison_free_only = cand.comparison_free_only;
                // The proof's budget is scaled by it (`ProofBudgetScale`). Without it a
                // worker proved every rewrite at the unscaled budget, ran out of time on
                // the larger trees, and left the loop to ask the same question again at
                // the budget it should have had: over one workload, 63 worker timeouts
                // (64 s) followed by 63 proofs on the loop (153 s), of which 3 succeeded.
                task->input.tree_size     = cand.tree_size;
                // Which reading the candidate is: the boolean cut is searched by the
                // boolean reading alone (`ProposeRewrite`), and that reading probes its
                // conditions on inputs seeded by the fingerprint, so a worker given
                // neither would answer a different question than the loop.
                task->input.node_limit    = cand.node_limit;
                task->input.fingerprint   = cand.fingerprint;
                task->leaf_needs_cast.reserve(cand.leaf_values.size());
                for (const auto *leaf : cand.leaf_values) {
                    task->leaf_needs_cast.push_back(
                        !leaf->getType()->isIntegerTy(cand.bitwidth)
                    );
                }
                const std::lock_guard< std::mutex > lock(mutex_);
                if (!by_key_.try_emplace(key, task).second) {
                    return false;
                }
                in_flight_.store(by_key_.size(), std::memory_order_relaxed);
                queue_.push_back(std::move(task));
                work_.notify_one();
                return true;
            }

            // Called by the loop on reaching `key`. A worker still on it is
            // waited for; a task no worker has started is withdrawn and the
            // loop solves it itself. True when a worker's answer is in the
            // outcome cache.
            bool Settle(const std::string &key, CobraStatistics &stats) {
                if (in_flight_.load(std::memory_order_relaxed) == 0) {
                    return false;
                }
                std::unique_lock< std::mutex > lock(mutex_);
                auto found = by_key_.find(key);
                if (found == by_key_.end()) {
                    return false;
                }
                auto task = found->second;
                by_key_.erase(found);
                in_flight_.store(by_key_.size(), std::memory_order_relaxed);
                if (task->state == Task::kPending) {
                    task->state = Task::kWithdrawn;
                    ++stats.background_withdrawn;
                    return false;
                }
                if (task->state == Task::kRunning) {
                    const auto begin = std::chrono::steady_clock::now();
                    done_.wait(lock, [&] { return task->state == Task::kDone; });
                    stats.background_wait_nanoseconds += Since(begin);
                }
                ++stats.background_settled;
                return true;
            }

            // The loop will not ask for `key`: a task no worker has started is
            // withdrawn, so the workers do not spend time on it and `Drain`
            // does not wait for it. One already running is left to finish.
            void Withdraw(const std::string &key, CobraStatistics &stats) {
                if (in_flight_.load(std::memory_order_relaxed) == 0) {
                    return;
                }
                const std::lock_guard< std::mutex > lock(mutex_);
                auto found = by_key_.find(key);
                if (found == by_key_.end() || found->second->state != Task::kPending) {
                    return;
                }
                found->second->state = Task::kWithdrawn;
                by_key_.erase(found);
                in_flight_.store(by_key_.size(), std::memory_order_relaxed);
                ++stats.background_withdrawn_unneeded;
            }

            // Withdraws everything `run` queued that has not started and waits
            // for what of it is running, so that no work outlives the run that
            // queued it and no worker is busy when the process exits. Another
            // run's tasks are its own: withdrawn here, they were lost to a run
            // still counting on them, and waited for, they kept this one
            // waiting on work that was not its own.
            void Drain(uint64_t run, CobraStatistics &stats) {
                std::unique_lock< std::mutex > lock(mutex_);
                if (auto it = cancel_by_run_.find(run); it != cancel_by_run_.end() && it->second != nullptr) {
                    it->second->store(true, std::memory_order_relaxed);
                }
                std::erase_if(queue_, [&](const std::shared_ptr< Task > &task) {
                    if (task->run != run) {
                        return false;
                    }
                    if (task->state == Task::kPending) {
                        task->state = Task::kWithdrawn;
                    }
                    return true;
                });
                std::erase_if(by_key_, [&](const auto &entry) { return entry.second->run == run; });
                in_flight_.store(by_key_.size(), std::memory_order_relaxed);
                const auto begin = std::chrono::steady_clock::now();
                done_.wait(lock, [&] { return running_by_run_[run] == 0; });
                running_by_run_.erase(run);
                cancel_by_run_.erase(run);
                stats.background_drain_nanoseconds += Since(begin);
            }

          private:
            struct Task
            {
                enum State : uint8_t { kPending, kRunning, kDone, kWithdrawn };

                std::string key;
                uint64_t run = 0;
                MBACandidate input{};
                CobraPassOptions options;
                uint32_t budget = 0;
                std::vector< bool > leaf_needs_cast;
                std::shared_ptr< std::atomic< bool > > cancelled;
                State state     = kPending;
            };

            static uint64_t Since(std::chrono::steady_clock::time_point begin) {
                return static_cast< uint64_t >(
                    std::chrono::duration_cast< std::chrono::nanoseconds >(
                        std::chrono::steady_clock::now() - begin
                    )
                        .count()
                );
            }

            static unsigned ThreadCount() {
                if (const char *count = std::getenv("COBRA_THREADS")) {
                    return static_cast< unsigned >(std::strtoul(count, nullptr, 10));
                }
                const unsigned hardware = std::thread::hardware_concurrency();
                return hardware > 3 ? std::min(3U, hardware / 3) : (hardware > 2 ? 1U : 0U);
            }

            explicit Speculation(unsigned threads) {
                for (unsigned index = 0; index < threads; ++index) {
                    // The search and the proof recurse over trees of up to a
                    // few thousand nodes, as they do on the loop's thread; a
                    // secondary thread's default stack is a fraction of that.
                    pthread_attr_t attributes;
                    pthread_attr_init(&attributes);
                    pthread_attr_setstacksize(&attributes, kStackBytes);
                    pthread_t thread;
                    if (pthread_create(&thread, &attributes, &Speculation::Work, this) == 0) {
                        pthread_detach(thread);
                        workers_.push_back(thread);
                    }
                    pthread_attr_destroy(&attributes);
                }
            }

            static void *Work(void *self) {
                static_cast< Speculation * >(self)->Loop();
                return nullptr;
            }

            void Loop() {
                for (;;) {
                    std::shared_ptr< Task > task;
                    {
                        std::unique_lock< std::mutex > lock(mutex_);
                        work_.wait(lock, [&] { return !queue_.empty(); });
                        task = std::move(queue_.front());
                        queue_.pop_front();
                        if (task->state != Task::kPending) {
                            continue;
                        }
                        task->state = Task::kRunning;
                        ++running_;
                        ++running_by_run_[task->run];
                    }
                    // A failure is the loop's to meet, where it would have met
                    // it without the workers: nothing is recorded for the key,
                    // and the loop solves the candidate itself.
                    try {
                        Solve(*task);
                    } catch (...) {
                    }
                    {
                        const std::lock_guard< std::mutex > lock(mutex_);
                        task->state = Task::kDone;
                        --running_;
                        --running_by_run_[task->run];
                    }
                    done_.notify_all();
                }
            }

            static void Solve(Task &task) {
                const auto is_cancelled = [&] {
                    return task.cancelled != nullptr
                        && task.cancelled->load(std::memory_order_relaxed);
                };
                if (is_cancelled()) {
                    return;
                }
                task.options.z3_settings.cancel = task.cancelled.get();
                const auto begin = std::chrono::steady_clock::now();
                CobraStatistics stats;
                auto verdict  = SolveVerdict::kUnsolved;
                auto proposal = ProposeRewrite(task.input, task.options, verdict, stats);
                if (is_cancelled()) {
                    return;
                }
                // Nothing found on an unfinished proof is no answer: the loop
                // asks for itself rather than being served a refusal.
                if (proposal == nullptr && RestedOnUnknown()) {
                    ++stats.background_solved;
                    stats.background_nanoseconds += Since(begin);
                    MergeStatistics(stats);
                    return;
                }
                OutcomeCache::Entry entry = proposal;
                // Only run speculative Bitwuzla proofs in background workers for full-root
                // candidates (`node_limit == 0`). Recut/sub-cut candidates (`node_limit != 0`)
                // still benefit from 4-core parallel `ProposeRewrite` search, while deferring
                // SMT verification to the main loop avoids running thousands of wasted solver
                // queries on proposals later rejected by `cost >= budget` or staleness.
                if (proposal != nullptr && task.input.node_limit == 0) {
                    bool reads_variable = false;
                    if (MinimumInstructions(
                            *proposal->expr, proposal->real_var_positions, task.leaf_needs_cast,
                            reads_variable
                        )
                        < task.budget)
                    {
                        bool unknown  = false;
                        const auto verify_begin = std::chrono::steady_clock::now();
                        const uint64_t cpu_begin = ThreadCpuNanoseconds();
                        // Verify strictly the proposed expression (`VerifyCandidate`, never
                        // substituting an `ordinary` fallback on a worker): if a `boolean` or
                        // `affine` proposal is refuted, leave `entry = proposal` unverified so
                        // the main thread checks exact live budget first and then runs
                        // `VerifyCandidateOrOrdinary` identically to `COBRA_THREADS=0`.
                        auto verified = VerifyCandidate(
                            task.input, *proposal, task.options, stats, &unknown
                        );
                        if (is_cancelled()) {
                            return;
                        }
                        if (verified != nullptr) {
                            entry = std::move(verified);
                        } else if (!unknown && !proposal->boolean_reading && !proposal->affine_reading) {
                            entry = nullptr;
                        }
                        // The same question at the same budget the loop would ask it
                        // with, so its timeout is recorded exactly as the loop's own is
                        // (`OutcomeCache::RecordUnknown`): the loop does not ask again.
                        // The rewrite stays unproved in the cache, never refused.
                        if (verified == nullptr && unknown) {
                            ++stats.background_unknown;
                            const uint64_t wall = Since(verify_begin);
                            stats.background_unknown_nanoseconds += wall;
                            const bool had_it = HadTheProcessor(wall, ThreadCpuNanoseconds() - cpu_begin);
                            stats.unknown_starved += had_it ? 0 : 1;
                            if (had_it) {
                                SharedOutcomeCache().RecordUnknown(
                                    task.key, ProofBudgetScale(task.input, task.options)
                                );
                            }
                            SharedOutcomeCache().MarkBackgroundUnknown(task.key);
                        }
                    } else {
                        ++stats.background_proofs_skipped;
                    }
                }
                SharedOutcomeCache().Insert(task.key, std::move(entry));
                ++stats.background_solved;
                stats.background_nanoseconds += Since(begin);
                MergeStatistics(stats);
            }

            static constexpr size_t kStackBytes = size_t{ 64 } << 20;

            std::mutex mutex_;
            std::condition_variable work_;
            std::condition_variable done_;
            std::deque< std::shared_ptr< Task > > queue_;
            std::unordered_map< std::string, std::shared_ptr< Task > > by_key_;
            std::atomic< size_t > in_flight_{ 0 };
            std::vector< pthread_t > workers_;
            unsigned running_ = 0;
            uint64_t last_run_ = 0;
            std::unordered_map< uint64_t, unsigned > running_by_run_;
            std::unordered_map< uint64_t, std::shared_ptr< std::atomic< bool > > > cancel_by_run_;
        };

        // A product by a constant with no reader but the one asking: `mul x, k`,
        // or `0 - mul x, k`, which is the product by `-k`.
        struct ConstantProduct
        {
            llvm::Value *factor = nullptr;
            int64_t multiplier  = 0;
        };

        std::optional< ConstantProduct > ConstantProductOf(llvm::Value *v, bool shared = false) {
            auto *inst = llvm::dyn_cast< llvm::BinaryOperator >(v);
            if (inst == nullptr || (!shared && !inst->hasOneUse()) || !inst->getType()->isIntegerTy()
                || inst->getType()->getIntegerBitWidth() > 64)
            {
                return std::nullopt;
            }
            if (inst->getOpcode() == llvm::Instruction::Mul) {
                for (unsigned side = 0; side < 2; ++side) {
                    if (const auto *k = llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(side))) {
                        return ConstantProduct{ inst->getOperand(1 - side), k->getSExtValue() };
                    }
                }
                return std::nullopt;
            }
            if (inst->getOpcode() == llvm::Instruction::Sub) {
                const auto *zero = llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(0));
                if (zero != nullptr && zero->isZero()) {
                    if (auto inner = ConstantProductOf(inst->getOperand(1), shared);
                        inner && inner->multiplier != std::numeric_limits< int64_t >::min())
                    {
                        return ConstantProduct{ inner->factor, -inner->multiplier };
                    }
                }
            }
            return std::nullopt;
        }

        // The common factor of two multipliers worth taking out: their greatest
        // common divisor, when what it leaves of each is small and it is not a
        // power of two (that is a shift either way). Zero when there is none.
        uint64_t CommonFactor(int64_t a, int64_t b) {
            if (a == 0 || b == 0 || a == std::numeric_limits< int64_t >::min()
                || b == std::numeric_limits< int64_t >::min())
            {
                return 0;
            }
            const uint64_t g = std::gcd(static_cast< uint64_t >(a < 0 ? -a : a),
                                        static_cast< uint64_t >(b < 0 ? -b : b));
            constexpr int64_t kSmall = int64_t{ 1 } << 16;
            if (g <= 1 || (g & (g - 1)) == 0) {
                return 0;
            }
            const int64_t qa = a / static_cast< int64_t >(g);
            const int64_t qb = b / static_cast< int64_t >(g);
            if (qa > kSmall || qa < -kSmall || qb > kSmall || qb < -kSmall) {
                return 0;
            }
            return g;
        }

        // `x * q`, spelled as the value itself when `q` is one.
        llvm::Value *Scale(llvm::IRBuilder<> &builder, llvm::Value *x, int64_t q) {
            if (q == 1) {
                return x;
            }
            return builder.CreateMul(x, llvm::ConstantInt::getSigned(x->getType(), q), "cobra.factor");
        }

        // A 64-bit value a 128-bit product reads: the operand of a zero extension
        // from at most 64 bits, extended to 64, or a constant below 2^64.
        llvm::Value *WordOfProduct(llvm::Value *operand, llvm::IRBuilder<> &builder) {
            auto *word = builder.getInt64Ty();
            if (const auto *constant = llvm::dyn_cast< llvm::ConstantInt >(operand)) {
                return constant->getValue().getActiveBits() <= 64
                    ? llvm::ConstantInt::get(word, constant->getValue().trunc(64))
                    : nullptr;
            }
            if (auto *extension = llvm::dyn_cast< llvm::ZExtInst >(operand)) {
                auto *source = extension->getOperand(0);
                if (source->getType()->isIntegerTy() && source->getType()->getIntegerBitWidth() <= 64) {
                    return builder.CreateZExt(source, word);
                }
            }
            return nullptr;
        }

        // The divisor `(x * m) >> s` is the quotient by, for every 64-bit `x`: the
        // `d` with `m = ceil(2^s / d)` whose error `m * d - 2^s` is at most
        // `2^(s - 64)`, the bound under which the product's rounding never reaches
        // the integer part (Granlund and Montgomery, "Division by invariant
        // integers using multiplication"). Nothing when there is none.
        std::optional< uint64_t > ExactDivisor(const llvm::APInt &multiplier, unsigned shift) {
            if (multiplier.isZero() || multiplier.getActiveBits() > 64 || shift < 64 || shift > 127) {
                return std::nullopt;
            }
            const llvm::APInt power = llvm::APInt::getOneBitSet(256, shift);
            const llvm::APInt m     = multiplier.zext(256);
            const llvm::APInt d     = llvm::APIntOps::RoundingUDiv(power, m, llvm::APInt::Rounding::UP);
            if (d.isZero() || d.getActiveBits() > 64) {
                return std::nullopt;
            }
            if (llvm::APIntOps::RoundingUDiv(power, d, llvm::APInt::Rounding::UP) != m) {
                return std::nullopt;
            }
            const llvm::APInt error = m * d - power;
            if (error.ugt(llvm::APInt::getOneBitSet(256, shift - 64))) {
                return std::nullopt;
            }
            return d.getZExtValue();
        }

        // The high word of the 128-bit product of two 64-bit values, in 64-bit
        // operations: each operand split into 32-bit halves, the four partial
        // products summed with their carries. Exact on every input.
        llvm::Value *HighWord(llvm::Value *a, llvm::Value *b, llvm::IRBuilder<> &builder) {
            auto *low_mask = builder.getInt64(0xFFFFFFFFULL);
            auto *a_low    = builder.CreateAnd(a, low_mask, "cobra.mulh.al");
            auto *a_high   = builder.CreateLShr(a, 32, "cobra.mulh.ah");
            auto *b_low    = builder.CreateAnd(b, low_mask, "cobra.mulh.bl");
            auto *b_high   = builder.CreateLShr(b, 32, "cobra.mulh.bh");
            auto *ll       = builder.CreateMul(a_low, b_low, "cobra.mulh.ll");
            auto *lh       = builder.CreateMul(a_low, b_high, "cobra.mulh.lh");
            auto *hl       = builder.CreateMul(a_high, b_low, "cobra.mulh.hl");
            auto *hh       = builder.CreateMul(a_high, b_high, "cobra.mulh.hh");
            // Below 3 * 2^32: the three 32-bit pieces of the middle column.
            auto *middle = builder.CreateAdd(
                builder.CreateAdd(builder.CreateLShr(ll, 32), builder.CreateAnd(lh, low_mask)),
                builder.CreateAnd(hl, low_mask), "cobra.mulh.mid"
            );
            return builder.CreateAdd(
                builder.CreateAdd(hh, builder.CreateLShr(lh, 32)),
                builder.CreateAdd(builder.CreateLShr(hl, 32), builder.CreateLShr(middle, 32)), "cobra.mulh"
            );
        }

        // 128-bit products of two 64-bit values written in 64-bit operations
        // (`CobraPassOptions::narrow_wide_products`). The expression language has
        // no 128-bit word, so every such product - which is how a lifter spells a
        // full-width `mul` - is a leaf of its own, and every reading of it a
        // variable independent of the value it multiplies. Where the product is
        // read through a truncation to at most 64 bits:
        //
        //   its low word is the 64-bit product;
        //   its high part shifted by `s >= 64` against a constant that is an
        //   exact reciprocal (`ExactDivisor`) is the quotient by that divisor -
        //   how a compiler divides by a constant - whose range the known bits of
        //   the division state;
        //   any other high part is the high word in 64-bit operations
        //   (`HighWord`), shifted by what is left of `s`.
        //
        // Each is the value it replaces on every input. A product read otherwise
        // stays, for those readers.
        bool NarrowWideProducts(llvm::Function &f, bool enabled) {
            if (!enabled) {
                return false;
            }
            bool changed = false;
            // The readers replaced, deleted with what only they read once the
            // products are done.
            llvm::SmallVector< llvm::WeakTrackingVH, 16 > replaced;
            llvm::SmallVector< llvm::Instruction *, 16 > products;
            for (auto &inst : llvm::instructions(f)) {
                if (inst.getOpcode() == llvm::Instruction::Mul && inst.getType()->isIntegerTy(128)) {
                    products.push_back(&inst);
                }
            }
            for (auto *product : products) {
                llvm::SmallVector< std::pair< llvm::TruncInst *, unsigned >, 4 > readers;
                for (llvm::User *user : product->users()) {
                    if (auto *trunc = llvm::dyn_cast< llvm::TruncInst >(user);
                        trunc != nullptr && trunc->getType()->getIntegerBitWidth() <= 64)
                    {
                        readers.emplace_back(trunc, 0);
                        continue;
                    }
                    auto *shift = llvm::dyn_cast< llvm::BinaryOperator >(user);
                    const auto *amount = shift != nullptr && shift->getOpcode() == llvm::Instruction::LShr
                        ? llvm::dyn_cast< llvm::ConstantInt >(shift->getOperand(1))
                        : nullptr;
                    if (amount == nullptr || shift->getOperand(0) != product || amount->getZExtValue() < 64
                        || amount->getZExtValue() > 127)
                    {
                        continue;
                    }
                    for (llvm::User *shifted : shift->users()) {
                        if (auto *trunc = llvm::dyn_cast< llvm::TruncInst >(shifted);
                            trunc != nullptr && trunc->getType()->getIntegerBitWidth() <= 64)
                        {
                            readers.emplace_back(trunc, static_cast< unsigned >(amount->getZExtValue()));
                        }
                    }
                }
                for (auto &[trunc, shift] : readers) {
                    llvm::IRBuilder<> builder(trunc);
                    llvm::Value *a = WordOfProduct(product->getOperand(0), builder);
                    llvm::Value *b = WordOfProduct(product->getOperand(1), builder);
                    if (a == nullptr || b == nullptr) {
                        continue;
                    }
                    if (llvm::isa< llvm::ConstantInt >(a)) {
                        std::swap(a, b);
                    }
                    llvm::Value *word = nullptr;
                    if (shift == 0) {
                        word = builder.CreateMul(a, b, "cobra.mull");
                    } else if (const auto *factor = llvm::dyn_cast< llvm::ConstantInt >(b);
                               factor != nullptr && ExactDivisor(factor->getValue(), shift).has_value())
                    {
                        word = builder.CreateUDiv(a, builder.getInt64(*ExactDivisor(factor->getValue(), shift)), "cobra.quotient");
                    } else {
                        word = HighWord(a, b, builder);
                        if (shift > 64) {
                            word = builder.CreateLShr(word, shift - 64);
                        }
                    }
                    llvm::Value *narrowed = builder.CreateZExtOrTrunc(word, trunc->getType());
                    trunc->replaceAllUsesWith(narrowed);
                    replaced.emplace_back(trunc);
                    changed = true;
                }
            }
            llvm::RecursivelyDeleteTriviallyDeadInstructions(replaced);
            return changed;
        }

        // Products of the same odd constant taken out of a sum and out of the arms
        // of a select, the way they were put in: `x * (g * p) + y * (g * q)` is
        // `(x * p + y * q) * g`, and `c ? x * (g * p) : y * (g * q)` is
        // `(c ? x * p : y * q) * g`, over the integers and so modulo the width.
        //
        // A tree that multiplies its values by a constant on every path is no
        // harder to search than one that does not - the products are linear -
        // but it is far harder to prove: a proof of `t == k * e` has to relate
        // products the solver bit-blasts, and one of a sign-split step written
        // with three products of a 64-bit constant did not finish in a minute,
        // where the same step with the constant taken out is proved in a second.
        // Taken out, the products meet in one place, and the tree under it is a
        // root of its own with nothing to multiply.
        //
        // Only where the product has no other reader, so nothing is computed
        // twice, and only for a factor the multipliers share as integers, with
        // small quotients: the rewrite trades two products by large constants for
        // one. No flag survives it.
        //
        // `shared` (`unblock_shared_values`): also where a product has other
        // readers. They keep it, and the sum reads the factor taken out all the
        // same: the tree it roots is the one that has to be proved, and the
        // products another reader holds make it no easier.
        bool HoistConstantFactors(llvm::Function &f, const llvm::DominatorTree &dominators, bool shared) {
            bool changed = false;
            for (unsigned round = 0; round < 4; ++round) {
                bool moved = false;
                for (auto &block : f) {
                    if (!dominators.isReachableFromEntry(&block)) {
                        continue;
                    }
                    for (auto it = block.begin(); it != block.end();) {
                        auto *inst = &*it++;
                        const unsigned opcode = inst->getOpcode();
                        const bool sum = opcode == llvm::Instruction::Add || opcode == llvm::Instruction::Sub;
                        auto *select = llvm::dyn_cast< llvm::SelectInst >(inst);
                        if (!sum && select == nullptr) {
                            continue;
                        }
                        if (!inst->getType()->isIntegerTy() || inst->getType()->getIntegerBitWidth() > 64) {
                            continue;
                        }
                        llvm::Value *left  = sum ? inst->getOperand(0) : select->getTrueValue();
                        llvm::Value *right = sum ? inst->getOperand(1) : select->getFalseValue();
                        if (left == right) {
                            continue;
                        }
                        const auto a = ConstantProductOf(left, shared);
                        const auto b = ConstantProductOf(right, shared);
                        if (!a || !b) {
                            continue;
                        }
                        const int64_t right_multiplier =
                            opcode == llvm::Instruction::Sub ? -b->multiplier : b->multiplier;
                        if (opcode == llvm::Instruction::Sub && b->multiplier == std::numeric_limits< int64_t >::min()) {
                            continue;
                        }
                        const uint64_t g = CommonFactor(a->multiplier, right_multiplier);
                        if (g == 0) {
                            continue;
                        }
                        llvm::IRBuilder<> builder(inst);
                        const auto gi  = static_cast< int64_t >(g);
                        auto *x        = Scale(builder, a->factor, a->multiplier / gi);
                        auto *y        = Scale(builder, b->factor, right_multiplier / gi);
                        llvm::Value *inner = sum ? builder.CreateAdd(x, y, "cobra.factor")
                                                 : builder.CreateSelect(select->getCondition(), x, y, "cobra.factor");
                        auto *product = builder.CreateMul(inner, llvm::ConstantInt::get(inst->getType(), g), "cobra.factor");
                        inst->replaceAllUsesWith(product);
                        product->takeName(inst);
                        llvm::RecursivelyDeleteTriviallyDeadInstructions(inst);
                        moved = changed = true;
                    }
                }
                if (!moved) {
                    break;
                }
            }
            return changed;
        }

        // `ConstantProductReading::kSharedLeaf`: the products of one value by
        // related constants - `x * c`, `x * -c`, `x * (c << k)`, one odd factor `p`
        // up to sign and a power of two (`FactorOf`, `RelatedFactors`) - written
        // over one product `y = x * p`, each as `±(y << k)` the way the solver
        // builds them shared (`SharedConstantProduct`). `y` is the function's own
        // `x * p` where one dominates every other product of the family, else a
        // new one right after `x`, which dominates them all; either way it loses
        // its poison flags, since the products it replaces now read it. The
        // shared products are marked with `kHeldProductMD`, which the collections
        // read as leaves (`HeldConstantProducts`). Over `y` a tree that reads
        // `x * p` and `x * 2p` under bitwise operators is a function of one
        // variable, where read linearly it holds two unrelated products of `x`
        // and goes on into what `x` is computed from.
        //
        // The writing is for this run's collections only: `Restore` puts every
        // product it replaced back as it was once the run is over (an optimiser
        // folds `(y << k)` into a product again anyway, and a pass that rewrote
        // the function each run would never let the others settle). What stays
        // is what the run's rewrites read: a new `y` some rewrite uses, and the
        // flags a used `y` lost.
        class SharedConstantProducts
        {
          public:
            SharedConstantProducts(
                llvm::Function &f, const llvm::DominatorTree &dominators,
                DemandedBitsOracle &demanded_bits
            )
                : kind_(f.getContext().getMDKindID(kHeldProductMD)) {
                struct Member
                {
                    llvm::BinaryOperator *product;
                    ProductFactor factor;
                    bool is_narrow = false;
                };
                // Products by constants, per value multiplied, in function order.
                // Also record narrow products (`mul iM (trunc iN X), C` or `mul iM Y, C`
                // where a wider `mul iN (zext iM Y), C` exists) so narrow-width copies
                // of a shared product unify onto `trunc(shared_product)`.
                llvm::MapVector< llvm::Value *, llvm::SmallVector< Member, 4 > > products;
                llvm::SmallVector< std::tuple< llvm::BinaryOperator *, llvm::Value *, ProductFactor >, 8 >
                    narrow_candidates;
                for (auto &inst : llvm::instructions(f)) {
                    if (inst.hasMetadata(kind_)) {
                        inst.setMetadata(kind_, nullptr);
                    }
                    auto *mul = llvm::dyn_cast< llvm::BinaryOperator >(&inst);
                    if (mul == nullptr || mul->getOpcode() != llvm::Instruction::Mul || !mul->getType()->isIntegerTy()
                        || mul->getType()->getIntegerBitWidth() > 64)
                    {
                        continue;
                    }
                    const unsigned width = mul->getType()->getIntegerBitWidth();
                    for (unsigned side = 0; side < 2; ++side) {
                        const auto *constant = llvm::dyn_cast< llvm::ConstantInt >(mul->getOperand(side));
                        auto *operand        = mul->getOperand(1 - side);
                        if (constant == nullptr || llvm::isa< llvm::Constant >(operand)) {
                            continue;
                        }
                        if (const auto factor = FactorOf(constant->getZExtValue(), width); factor && factor->odd != 1) {
                            products[operand].push_back({ mul, *factor, false });
                            if (auto *tr = llvm::dyn_cast< llvm::TruncInst >(operand);
                                tr != nullptr && tr->getSrcTy()->isIntegerTy()
                                && tr->getSrcTy()->getIntegerBitWidth() <= 64)
                            {
                                narrow_candidates.emplace_back(mul, tr->getOperand(0), *factor);
                            } else {
                                narrow_candidates.emplace_back(mul, operand, *factor);
                            }
                        }
                        break;
                    }
                }
                // Attach narrow products whose base matches a wider product's base
                // (either `trunc(wide_op)` or `wide_op = zext(narrow_op)`).
                for (const auto &[narrow_mul, narrow_base, narrow_factor] : narrow_candidates) {
                    const unsigned narrow_w = narrow_mul->getType()->getIntegerBitWidth();
                    const uint64_t nmask    = Bitmask(narrow_w);
                    for (auto &[wide_op, wide_list] : products) {
                        if (!wide_op->getType()->isIntegerTy()
                            || wide_op->getType()->getIntegerBitWidth() <= narrow_w)
                        {
                            continue;
                        }
                        bool matches_base = (wide_op == narrow_base);
                        if (!matches_base) {
                            if (const auto *ze = llvm::dyn_cast< llvm::ZExtInst >(wide_op);
                                ze != nullptr && ze->getOperand(0) == narrow_base)
                            {
                                matches_base = true;
                            } else if (const auto *se = llvm::dyn_cast< llvm::SExtInst >(wide_op);
                                       se != nullptr && se->getOperand(0) == narrow_base
                                       && se->getSrcTy()->isIntegerTy()
                                       && se->getSrcTy()->getIntegerBitWidth() >= narrow_w)
                            {
                                matches_base = true;
                            }
                        }
                        if (!matches_base) {
                            continue;
                        }
                        for (const auto &wm : wide_list) {
                            if (!wm.is_narrow && (wm.factor.odd & nmask) == narrow_factor.odd) {
                                ProductFactor lifted = narrow_factor;
                                lifted.odd           = wm.factor.odd;
                                wide_list.push_back({ narrow_mul, lifted, true });
                                break;
                            }
                        }
                    }
                }
                // Replaced products are erased once every family is done: a product
                // may itself be the value another family multiplies, and stays a
                // valid key until then.
                llvm::SmallVector< llvm::Instruction *, 8 > dead;
                for (auto &[operand, all] : products) {
                    // What still multiplies this value: a family met earlier may have
                    // replaced the value itself.
                    llvm::SmallVector< Member, 4 > members;
                    for (const auto &member : all) {
                        if (!llvm::is_contained(dead, member.product)
                            && (member.is_narrow
                                || llvm::is_contained(member.product->operands(), operand)))
                        {
                            members.push_back(member);
                        }
                    }
                    if (members.size() < 2 || llvm::is_contained(dead, operand)) {
                        continue;
                    }
                    // One family per odd factor, prioritizing odd factors that already
                    // have an unshifted positive representative (`x * odd`), so sibling
                    // products whose multipliers agree modulo `2^K` on all their demanded
                    // bits unify onto the existing anchor.
                    llvm::SmallVector< uint64_t, 4 > odds;
                    for (const auto &member : members) {
                        if (!llvm::is_contained(odds, member.factor.odd)) {
                            odds.push_back(member.factor.odd);
                        }
                    }
                    const auto has_direct_anchor = [&](uint64_t o) {
                        return llvm::any_of(members, [&](const Member &m) {
                            return !m.is_narrow && m.factor.odd == o && m.factor.shift == 0
                                && !m.factor.negated;
                        });
                    };
                    std::stable_sort(odds.begin(), odds.end(), [&](uint64_t a, uint64_t b) {
                        return has_direct_anchor(a) && !has_direct_anchor(b);
                    });
                    llvm::SmallPtrSet< const llvm::BinaryOperator *, 8 > claimed;
                    for (const uint64_t odd : odds) {
                        llvm::SmallVector< Member, 4 > family;
                        for (const auto &member : members) {
                            if (claimed.contains(member.product)) {
                                continue;
                            }
                            if (member.factor.odd == odd) {
                                family.push_back(member);
                                continue;
                            }
                            // Demanded-bit congruence unification: if `member` computes
                            // `x * c_b` and `±((x * odd) << member.factor.shift)` agrees
                            // with `x * c_b` on every demanded bit of `member.product`
                            // (i.e. `2^K | (c_a - c_b)` with `demanded(member) < 2^K`),
                            // unify `member` into `odd`'s shared-product family.
                            if (!member.is_narrow && member.product->getType()->isIntegerTy()
                                && member.product->getType()->getIntegerBitWidth() <= 64)
                            {
                                const uint32_t mw    = member.product->getType()->getIntegerBitWidth();
                                const uint64_t wmask = Bitmask(mw);
                                const uint64_t c_b   = ((member.factor.negated
                                                           ? (0ULL - member.factor.odd)
                                                           : member.factor.odd)
                                                        << member.factor.shift)
                                    & wmask;
                                uint64_t dem_b = UINT64_MAX;
                                bool matched   = false;
                                for (const bool neg : { false, true }) {
                                    const uint64_t c_a =
                                        ((neg ? (0ULL - odd) : odd) << member.factor.shift) & wmask;
                                    const uint64_t diff = (c_a - c_b) & wmask;
                                    const uint32_t agree_bits =
                                        diff == 0 ? mw : static_cast< uint32_t >(std::countr_zero(diff));
                                    if (agree_bits == 0) {
                                        continue;
                                    }
                                    if (dem_b == UINT64_MAX) {
                                        dem_b = demanded_bits.MaskOf(member.product) & wmask;
                                    }
                                    if (dem_b != 0 && (dem_b & ~Bitmask(agree_bits)) == 0) {
                                        Member unified          = member;
                                        unified.factor.odd      = odd;
                                        unified.factor.negated  = neg;
                                        family.push_back(unified);
                                        matched = true;
                                        break;
                                    }
                                }
                                (void) matched;
                            }
                        }
                        const bool related = family.size() >= 2
                            && llvm::any_of(family, [&](const Member &a) {
                                   return llvm::any_of(family, [&](const Member &b) {
                                       return a.is_narrow != b.is_narrow || a.factor.shift != b.factor.shift
                                           || a.factor.negated != b.factor.negated;
                                   });
                               });
                        if (!related) {
                            continue;
                        }
                        // Only mutate IR when >= 2 members of this family actually feed a
                        // common downstream integer/comparison expression (within bounded
                        // forward fan-out), avoiding pointless IR churn + 2x AM.invalidate()
                        // on unrelated products in separate dead/independent paths.
                        bool has_common_consumer = false;
                        llvm::DenseMap< const llvm::Instruction *, uint32_t > reached_by;
                        for (size_t mi = 0; mi < family.size() && !has_common_consumer; ++mi) {
                            const uint32_t bit = mi < 32 ? (uint32_t{ 1 } << mi) : uint32_t{ 1 } << 31;
                            llvm::SmallVector< const llvm::Instruction *, 16 > work{ family[mi].product };
                            llvm::SmallPtrSet< const llvm::Instruction *, 32 > visited;
                            visited.insert(family[mi].product);
                            size_t steps = 0;
                            while (!work.empty() && steps < 64 && !has_common_consumer) {
                                const auto *cur = work.pop_back_val();
                                ++steps;
                                for (const auto *u : cur->users()) {
                                    const auto *ui = llvm::dyn_cast< llvm::Instruction >(u);
                                    if (ui == nullptr || ui->isTerminator()
                                        || llvm::isa< llvm::StoreInst, llvm::CallBase >(ui))
                                    {
                                        continue;
                                    }
                                    uint32_t &mask = reached_by[ui];
                                    if (mask != 0 && (mask & ~bit) != 0) {
                                        has_common_consumer = true;
                                        break;
                                    }
                                    mask |= bit;
                                    if (visited.insert(ui).second) {
                                        work.push_back(ui);
                                    }
                                }
                            }
                        }
                        if (!has_common_consumer) {
                            continue;
                        }
                        for (const auto &member : family) {
                            claimed.insert(member.product);
                        }
                        llvm::BinaryOperator *shared = nullptr;
                        for (const auto &member : family) {
                            if (!member.is_narrow && member.factor.shift == 0 && !member.factor.negated
                                && llvm::all_of(family, [&](const Member &other) {
                                       return other.product == member.product
                                           || dominators.dominates(member.product, other.product);
                                   }))
                            {
                                shared = member.product;
                                break;
                            }
                        }
                        if (shared != nullptr) {
                            reused_.push_back({ shared, shared->hasNoSignedWrap(), shared->hasNoUnsignedWrap() });
                            shared->dropPoisonGeneratingFlags();
                        } else {
                            std::optional< llvm::BasicBlock::iterator > at;
                            if (auto *def = llvm::dyn_cast< llvm::Instruction >(operand)) {
                                at = def->getInsertionPointAfterDef();
                            } else if (llvm::isa< llvm::Argument >(operand)) {
                                at = f.getEntryBlock().getFirstInsertionPt();
                            }
                            if (!at) {
                                continue;
                            }
                            llvm::IRBuilder<> builder((*at)->getParent(), *at);
                            shared = llvm::cast< llvm::BinaryOperator >(builder.CreateMul(
                                operand, llvm::ConstantInt::get(operand->getType(), odd), "cobra.product"
                            ));
                            created_.emplace_back(shared);
                        }
                        for (const auto &member : family) {
                            if (member.product == shared) {
                                continue;
                            }
                            if (!member.is_narrow && member.factor.shift == 0 && !member.factor.negated) {
                                // The same product computed twice: it is `y`, for good.
                                member.product->replaceAllUsesWith(shared);
                                dead.push_back(member.product);
                                merged_ = true;
                                continue;
                            }
                            if (member.is_narrow && !dominators.dominates(shared, member.product)) {
                                continue;
                            }
                            llvm::IRBuilder<> builder(member.product);
                            llvm::Value *value = shared;
                            if (member.is_narrow) {
                                value = builder.CreateTrunc(
                                    value, member.product->getType(), "cobra.product"
                                );
                            }
                            if (member.factor.shift != 0) {
                                value = builder.CreateShl(value, member.factor.shift, "cobra.product");
                            }
                            if (member.factor.negated) {
                                value = builder.CreateNeg(value, "cobra.product");
                            }
                            Replaced record{ value, member.product->getOperand(0), member.product->getOperand(1),
                                             member.product->hasNoSignedWrap(), member.product->hasNoUnsignedWrap(),
                                             {} };
                            member.product->getAllMetadata(record.metadata);
                            member.product->replaceAllUsesWith(value);
                            value->takeName(member.product);
                            dead.push_back(member.product);
                            replaced_.push_back(std::move(record));
                        }
                        shared->setMetadata(kind_, llvm::MDNode::get(f.getContext(), {}));
                    }
                }
                for (auto *product : dead) {
                    product->eraseFromParent();
                }
            }

            // Whether the function was written over shared products at all.
            bool Any() const { return !replaced_.empty() || merged_; }

            // Whether a duplicate product was merged into its family's `y`: a
            // change that stays.
            bool Merged() const { return merged_; }

            unsigned Kind() const { return kind_; }

            // Every replaced product back as it was, a new `y` nothing reads
            // removed, every mark removed, and - when the run rewrote nothing -
            // the flags a reused `y` lost given back: the function is then the
            // one the run was given.
            void Restore(llvm::Function &f, bool rewritten) {
                for (auto &record : replaced_) {
                    auto *value = llvm::dyn_cast_or_null< llvm::Instruction >(static_cast< llvm::Value * >(record.value));
                    llvm::Value *left  = record.left;
                    llvm::Value *right = record.right;
                    // Gone: its readers were rewritten. Or what it multiplied is
                    // gone, and it reads as the shared product's replacement.
                    if (value == nullptr || left == nullptr || right == nullptr) {
                        continue;
                    }
                    if (value->use_empty()) {
                        llvm::RecursivelyDeleteTriviallyDeadInstructions(value);
                        continue;
                    }
                    llvm::IRBuilder<> builder(value);
                    llvm::Value *rebuilt = builder.CreateMul(left, right);
                    if (auto *product = llvm::dyn_cast< llvm::BinaryOperator >(rebuilt)) {
                        if (!rewritten) {
                            product->setHasNoSignedWrap(record.nsw);
                            product->setHasNoUnsignedWrap(record.nuw);
                        }
                        for (const auto &[kind, node] : record.metadata) {
                            product->setMetadata(kind, node);
                        }
                        product->takeName(value);
                    }
                    value->replaceAllUsesWith(rebuilt);
                    llvm::RecursivelyDeleteTriviallyDeadInstructions(value);
                }
                for (auto &handle : created_) {
                    if (auto *product = llvm::dyn_cast_or_null< llvm::Instruction >(static_cast< llvm::Value * >(handle));
                        product != nullptr && product->use_empty())
                    {
                        product->eraseFromParent();
                    }
                }
                if (!rewritten) {
                    for (auto &[handle, nsw, nuw] : reused_) {
                        if (auto *product = llvm::dyn_cast_or_null< llvm::BinaryOperator >(
                                static_cast< llvm::Value * >(handle)
                            ))
                        {
                            product->setHasNoSignedWrap(nsw);
                            product->setHasNoUnsignedWrap(nuw);
                        }
                    }
                }
                for (auto &inst : llvm::instructions(f)) {
                    if (inst.hasMetadata(kind_)) {
                        inst.setMetadata(kind_, nullptr);
                    }
                }
            }

          private:
            struct Replaced
            {
                // What the product reads as for the run: deletion is tracked,
                // a replacement is not (a rewrite of it is the run's own).
                llvm::WeakVH value;
                // What it multiplied, followed through a rewrite of it (the same
                // value).
                llvm::WeakTrackingVH left;
                llvm::WeakTrackingVH right;
                bool nsw;
                bool nuw;
                llvm::SmallVector< std::pair< unsigned, llvm::MDNode * >, 4 > metadata;
            };

            unsigned kind_;
            std::vector< Replaced > replaced_;
            std::vector< llvm::WeakVH > created_;
            std::vector< std::tuple< llvm::WeakVH, bool, bool > > reused_;
            bool merged_ = false;
        };

        // An extension of a bitwise operation of a narrow value and a constant,
        // where the same extension of the value itself is already computed:
        // `sext(b ^ k)` is `sext(b) ^ sext(k)`, and likewise for `and` and `or`,
        // and for `zext` with the zero extension of the constant - an extension
        // copies a bit into the bits above it, and a bitwise operation does the
        // same to every bit. Written over the extension the function already
        // holds, the tree reads one leaf where it read two: `sext(b)` and
        // `sext(~b)` are independent variables to the search, and no rewrite of
        // the tree holds for every pair of them.
        //
        // Only over an extension that dominates the one rewritten, so nothing is
        // computed that was not; the rewrite trades an extension for the bitwise
        // operation it had under it.
        //
        // `shared` (`unblock_shared_values`): also where the bitwise operation
        // has other readers. It stays for them, and the extension is still traded
        // for the operation over the one the function holds - no instruction more.
        bool WidenExtendedBitwise(llvm::Function &f, const llvm::DominatorTree &dominators, bool shared) {
            bool changed = false;
            for (auto &block : f) {
                if (!dominators.isReachableFromEntry(&block)) {
                    continue;
                }
                for (auto it = block.begin(); it != block.end();) {
                    auto *ext = llvm::dyn_cast< llvm::CastInst >(&*it++);
                    if (ext == nullptr
                        || (ext->getOpcode() != llvm::Instruction::SExt
                            && ext->getOpcode() != llvm::Instruction::ZExt))
                    {
                        continue;
                    }
                    auto *op = llvm::dyn_cast< llvm::BinaryOperator >(ext->getOperand(0));
                    if (op == nullptr || (!shared && !op->hasOneUse())
                        || (op->getOpcode() != llvm::Instruction::Xor
                            && op->getOpcode() != llvm::Instruction::And
                            && op->getOpcode() != llvm::Instruction::Or))
                    {
                        continue;
                    }
                    auto *constant = llvm::dyn_cast< llvm::ConstantInt >(op->getOperand(1));
                    llvm::Value *narrow = op->getOperand(0);
                    if (constant == nullptr) {
                        constant = llvm::dyn_cast< llvm::ConstantInt >(op->getOperand(0));
                        narrow   = op->getOperand(1);
                    }
                    if (constant == nullptr) {
                        continue;
                    }
                    llvm::Instruction *existing = nullptr;
                    for (auto *user : narrow->users()) {
                        auto *other = llvm::dyn_cast< llvm::CastInst >(user);
                        if (other != nullptr && other != ext && other->getOpcode() == ext->getOpcode()
                            && other->getType() == ext->getType() && dominators.dominates(other, ext))
                        {
                            existing = other;
                            break;
                        }
                    }
                    if (existing == nullptr) {
                        continue;
                    }
                    const llvm::APInt wide = ext->getOpcode() == llvm::Instruction::SExt
                        ? constant->getValue().sext(ext->getType()->getIntegerBitWidth())
                        : constant->getValue().zext(ext->getType()->getIntegerBitWidth());
                    llvm::IRBuilder<> builder(ext);
                    auto *rebuilt = builder.CreateBinOp(
                        op->getOpcode(), existing, llvm::ConstantInt::get(ext->getType(), wide), "cobra.widened"
                    );
                    ext->replaceAllUsesWith(rebuilt);
                    rebuilt->takeName(ext);
                    llvm::RecursivelyDeleteTriviallyDeadInstructions(ext);
                    changed = true;
                }
            }
            return changed;
        }

        // The sign bit of a value where it is the exclusive or of the sign bits
        // of other values and a constant: of `x ^ y`, of `sext(x)` and
        // `ashr(x, n)`, of `x | k` and `x & k`, of a zero extension and of a
        // constant. `atoms` are the values, each once and sorted, and `flip` the
        // constant; a value read no further is an atom of its own. So
        // `h ^ sext(ashr(b, 7))` and `h ^ sext(b)`, for a byte `b`, have the one
        // sign bit, that of `h` exclusive or that of `b`.
        struct SignBit {
            llvm::SmallVector< const llvm::Value *, 4 > atoms;
            bool flip = false;
        };

        constexpr unsigned kSignBitDepth = 8;

        SignBit SignBitOf(const llvm::Value *value, unsigned depth = 0) {
            SignBit result;
            if (const auto *constant = llvm::dyn_cast< llvm::ConstantInt >(value)) {
                result.flip = constant->isNegative();
                return result;
            }
            const auto *inst = llvm::dyn_cast< llvm::Instruction >(value);
            if (inst != nullptr && depth < kSignBitDepth) {
                switch (inst->getOpcode()) {
                    case llvm::Instruction::SExt:
                    case llvm::Instruction::AShr:
                        return SignBitOf(inst->getOperand(0), depth + 1);
                    case llvm::Instruction::ZExt:
                        return result;
                    case llvm::Instruction::Xor: {
                        const SignBit left  = SignBitOf(inst->getOperand(0), depth + 1);
                        const SignBit right = SignBitOf(inst->getOperand(1), depth + 1);
                        result.flip         = left.flip != right.flip;
                        std::set_symmetric_difference(
                            left.atoms.begin(), left.atoms.end(), right.atoms.begin(), right.atoms.end(),
                            std::back_inserter(result.atoms)
                        );
                        return result;
                    }
                    case llvm::Instruction::Or:
                    case llvm::Instruction::And:
                        if (const auto *k = llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(1))) {
                            // `x | k` with the sign of `k` set, and `x & k` with it
                            // clear, have that sign whatever `x` is.
                            const bool set = k->isNegative();
                            if ((inst->getOpcode() == llvm::Instruction::Or) == set) {
                                result.flip = set;
                                return result;
                            }
                            return SignBitOf(inst->getOperand(0), depth + 1);
                        }
                        break;
                    default:
                        break;
                }
            }
            result.atoms.push_back(value);
            return result;
        }

        // A comparison that tests the sign of a value: the value, and whether it
        // is negative where the comparison is true.
        std::optional< std::pair< const llvm::Value *, bool > > SignTest(const llvm::Value *value) {
            const auto *cmp = llvm::dyn_cast< llvm::ICmpInst >(value);
            if (cmp == nullptr || !cmp->getOperand(0)->getType()->isIntegerTy()) {
                return std::nullopt;
            }
            const auto *constant = llvm::dyn_cast< llvm::ConstantInt >(cmp->getOperand(1));
            if (constant == nullptr) {
                return std::nullopt;
            }
            const llvm::APInt &k        = constant->getValue();
            const llvm::Value *tested   = cmp->getOperand(0);
            const auto negative_when    = [&](bool negative) {
                return std::optional< std::pair< const llvm::Value *, bool > >({ tested, negative });
            };
            switch (cmp->getPredicate()) {
                case llvm::ICmpInst::ICMP_SLT: if (k.isZero()) return negative_when(true); break;
                case llvm::ICmpInst::ICMP_SLE: if (k.isAllOnes()) return negative_when(true); break;
                case llvm::ICmpInst::ICMP_SGT: if (k.isAllOnes()) return negative_when(false); break;
                case llvm::ICmpInst::ICMP_SGE: if (k.isZero()) return negative_when(false); break;
                case llvm::ICmpInst::ICMP_ULT: if (k.isMinSignedValue()) return negative_when(false); break;
                case llvm::ICmpInst::ICMP_ULE: if (k.isMaxSignedValue()) return negative_when(false); break;
                case llvm::ICmpInst::ICMP_UGT: if (k.isMaxSignedValue()) return negative_when(true); break;
                case llvm::ICmpInst::ICMP_UGE: if (k.isMinSignedValue()) return negative_when(true); break;
                default: break;
            }
            return std::nullopt;
        }

        // What a reading under a condition may take for granted: the condition
        // has the value `taken`, and where it tests a sign, the exclusive or of
        // the sign bits of `sign_atoms` is `sign_parity`.
        struct ArmFacts {
            const llvm::Value *condition = nullptr;
            bool taken                   = false;
            llvm::SmallVector< const llvm::Value *, 4 > sign_atoms;
            bool sign_parity = false;
        };

        // The instructions the readings of one root build, shared between them:
        // the same operation over the same operands is built once, so two
        // readings that come to the same computation come to the same value.
        class ArmBuilds {
          public:
            ArmBuilds(llvm::Instruction &at, const llvm::SimplifyQuery &query) : at_(at), query_(query) {}

            // `like` with `operands`, or the binary operation `opcode` over them
            // when `like` is null: what an instruction built before is, what
            // the simplification makes of it, or a new one before `at`.
            llvm::Value *
            Make(llvm::Instruction *like, unsigned opcode, llvm::ArrayRef< llvm::Value * > operands) {
                std::vector< uintptr_t > key{ like != nullptr ? like->getOpcode() : opcode };
                if (const auto *cmp = llvm::dyn_cast_or_null< llvm::CmpInst >(like)) {
                    key.push_back(cmp->getPredicate());
                }
                key.push_back(reinterpret_cast< uintptr_t >(
                    like != nullptr ? like->getType() : operands.front()->getType()
                ));
                for (llvm::Value *operand : operands) {
                    key.push_back(reinterpret_cast< uintptr_t >(operand));
                }
                if (auto found = made_.find(key); found != made_.end()) {
                    return found->second;
                }
                if (operands.size() == 2 && llvm::Instruction::isCommutative(static_cast< unsigned >(key[0]))) {
                    std::vector< uintptr_t > swapped = key;
                    std::swap(swapped[swapped.size() - 1], swapped[swapped.size() - 2]);
                    if (auto found = made_.find(swapped); found != made_.end()) {
                        return found->second;
                    }
                }
                llvm::Instruction *made = nullptr;
                if (like != nullptr) {
                    made = like->clone();
                    for (unsigned i = 0; i < operands.size(); ++i) {
                        made->setOperand(i, operands[i]);
                    }
                    made->dropPoisonGeneratingFlags();
                    made->dropUnknownNonDebugMetadata();
                } else {
                    made = llvm::BinaryOperator::Create(
                        static_cast< llvm::Instruction::BinaryOps >(opcode), operands[0], operands[1]
                    );
                }
                made->setName("cobra.arm");
                made->insertBefore(&at_);
                llvm::Value *result = made;
                if (llvm::Value *simpler = llvm::simplifyInstruction(made, query_.getWithInstruction(made))) {
                    made->eraseFromParent();
                    result = simpler;
                } else {
                    built.push_back(made);
                }
                made_[key] = result;
                return result;
            }

            // The instructions built, in the order they were.
            llvm::SmallVector< llvm::Instruction *, 16 > built;

          private:
            llvm::Instruction &at_;
            const llvm::SimplifyQuery &query_;
            std::map< std::vector< uintptr_t >, llvm::Value * > made_;
        };

        // Reads a value again with what a condition says: a value equal to the
        // one read wherever the condition is what `facts` says it is, built from
        // the value's operations with the operands read that way. What could not
        // be read differently is the value itself, and nothing is built for it.
        class ArmReader {
          public:
            static constexpr unsigned kBudget = 64;

            ArmReader(const ArmFacts &facts, ArmBuilds &builds) : facts_(facts), builds_(builds) {}

            llvm::Value *Read(llvm::Value *value) {
                if (auto found = read_.find(value); found != read_.end()) {
                    return found->second;
                }
                llvm::Value *result = ReadOnce(value);
                read_[value]        = result;
                return result;
            }

            // The instructions read as something else: what the arm, as the
            // `select` reads it, no longer needs once it reads the new value.
            void Rewritten(llvm::SmallPtrSetImpl< const llvm::Instruction * > &into) const {
                for (const auto &[value, read] : read_) {
                    if (read != value) {
                        if (const auto *inst = llvm::dyn_cast< llvm::Instruction >(value)) {
                            into.insert(inst);
                        }
                    }
                }
            }

          private:
            // The sign of `value` where it is read, when that is known.
            std::optional< bool > KnownSign(const llvm::Value *value) const {
                const SignBit sign = SignBitOf(value);
                if (sign.atoms.empty()) {
                    return sign.flip;
                }
                if (!facts_.sign_atoms.empty() && sign.atoms == facts_.sign_atoms) {
                    return facts_.sign_parity != sign.flip;
                }
                return std::nullopt;
            }

            // The value of a condition where it is read, when that is known.
            std::optional< bool > Decided(const llvm::Value *condition) const {
                if (condition == facts_.condition) {
                    return facts_.taken;
                }
                if (const auto test = SignTest(condition)) {
                    if (const auto sign = KnownSign(test->first)) {
                        return *sign == test->second;
                    }
                }
                return std::nullopt;
            }

            // `y` where `value` is `0 - y`.
            static llvm::Value *Negated(llvm::Value *value) {
                llvm::Value *y = nullptr;
                return llvm::PatternMatch::match(value, llvm::PatternMatch::m_Neg(llvm::PatternMatch::m_Value(y)))
                    ? y
                    : nullptr;
            }

            // A product by a constant with its negations taken into the constant,
            // `(0 - y) * k` as `y * -k`, so that the two sides of a split by sign
            // come to the one product they compute.
            llvm::Value *Product(llvm::Value *a, llvm::Value *b) {
                if (llvm::isa< llvm::ConstantInt >(a) && !llvm::isa< llvm::ConstantInt >(b)) {
                    std::swap(a, b);
                }
                auto *k = llvm::dyn_cast< llvm::ConstantInt >(b);
                if (k != nullptr) {
                    if (llvm::Value *y = Negated(a)) {
                        return builds_.Make(
                            nullptr, llvm::Instruction::Mul, { y, llvm::ConstantInt::get(k->getType(), -k->getValue()) }
                        );
                    }
                }
                return builds_.Make(nullptr, llvm::Instruction::Mul, { a, b });
            }

            // `0 - r`, with a negation or a product by a constant under it taken in.
            llvm::Value *Negation(llvm::Value *r) {
                if (llvm::Value *y = Negated(r)) {
                    return y;
                }
                llvm::Value *y      = nullptr;
                llvm::ConstantInt *k = nullptr;
                namespace pm        = llvm::PatternMatch;
                if (pm::match(r, pm::m_Mul(pm::m_Value(y), pm::m_ConstantInt(k)))) {
                    return Product(y, llvm::ConstantInt::get(k->getType(), -k->getValue()));
                }
                return builds_.Make(nullptr, llvm::Instruction::Sub, { llvm::ConstantInt::get(r->getType(), 0), r });
            }

            llvm::Value *ReadOnce(llvm::Value *value) {
                if (value->getType()->isIntegerTy(1)) {
                    if (const auto decided = Decided(value)) {
                        return llvm::ConstantInt::getBool(value->getType(), *decided);
                    }
                }
                auto *inst = llvm::dyn_cast< llvm::Instruction >(value);
                if (inst == nullptr || budget_ == 0 || !inst->getType()->isIntegerTy()) {
                    return value;
                }
                // `abs(x)` where the sign of `x` is known is `x` or `0 - x`.
                if (auto *abs = llvm::dyn_cast< llvm::IntrinsicInst >(inst);
                    abs != nullptr && abs->getIntrinsicID() == llvm::Intrinsic::abs)
                {
                    --budget_;
                    if (const auto negative = KnownSign(abs->getArgOperand(0))) {
                        llvm::Value *x = Read(abs->getArgOperand(0));
                        return *negative ? Negation(x) : x;
                    }
                    return value;
                }
                const bool pure = (llvm::isa< llvm::BinaryOperator >(inst) && !inst->isIntDivRem())
                    || llvm::isa< llvm::CastInst >(inst) || llvm::isa< llvm::ICmpInst >(inst)
                    || llvm::isa< llvm::SelectInst >(inst);
                if (!pure) {
                    return value;
                }
                --budget_;
                if (auto *select = llvm::dyn_cast< llvm::SelectInst >(inst)) {
                    if (const auto decided = Decided(select->getCondition())) {
                        return Read(*decided ? select->getTrueValue() : select->getFalseValue());
                    }
                }
                if (const auto *k = llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(inst->getNumOperands() - 1));
                    k != nullptr && llvm::isa< llvm::BinaryOperator >(inst))
                {
                    llvm::Value *x = inst->getOperand(0);
                    if (const auto negative = KnownSign(x)) {
                        const llvm::APInt &c = k->getValue();
                        auto *type           = inst->getType();
                        const unsigned width = c.getBitWidth();
                        switch (inst->getOpcode()) {
                            case llvm::Instruction::And:
                                if (c.isMaxSignedValue() && !*negative) {
                                    return Read(x);
                                }
                                if (c.isMinSignedValue()) {
                                    return llvm::ConstantInt::get(type, *negative ? c : llvm::APInt(width, 0));
                                }
                                break;
                            case llvm::Instruction::Or:
                                if (c.isMinSignedValue() && *negative) {
                                    return Read(x);
                                }
                                if (c.isMaxSignedValue()) {
                                    return llvm::ConstantInt::get(type, *negative ? llvm::APInt::getAllOnes(width) : c);
                                }
                                break;
                            case llvm::Instruction::LShr:
                                if (c == width - 1) {
                                    return llvm::ConstantInt::get(type, *negative ? 1 : 0);
                                }
                                break;
                            case llvm::Instruction::AShr:
                                if (c == width - 1) {
                                    return *negative ? llvm::ConstantInt::getAllOnesValue(type)
                                                     : llvm::ConstantInt::get(type, 0);
                                }
                                break;
                            default:
                                break;
                        }
                    }
                }
                llvm::SmallVector< llvm::Value *, 3 > operands;
                bool differs = false;
                for (llvm::Value *operand : inst->operands()) {
                    operands.push_back(Read(operand));
                    differs |= operands.back() != operand;
                }
                if (!differs) {
                    return value;
                }
                if (inst->getOpcode() == llvm::Instruction::Mul) {
                    return Product(operands[0], operands[1]);
                }
                if (llvm::PatternMatch::match(inst, llvm::PatternMatch::m_Neg(llvm::PatternMatch::m_Value()))) {
                    return Negation(operands[1]);
                }
                return builds_.Make(inst, 0, operands);
            }

            const ArmFacts &facts_;
            ArmBuilds &builds_;
            llvm::DenseMap< llvm::Value *, llvm::Value * > read_;
            unsigned budget_ = kBudget;
        };

        // The instructions that die with `start` once its users have: those whose
        // every user is in `dead`, from `start` down through their operands.
        void CollectDead(llvm::Value *start, llvm::SmallPtrSetImpl< llvm::Instruction * > &dead) {
            llvm::SmallVector< llvm::Value *, 16 > pending{ start };
            while (!pending.empty()) {
                auto *inst = llvm::dyn_cast< llvm::Instruction >(pending.pop_back_val());
                if (inst == nullptr || dead.contains(inst) || inst->mayHaveSideEffects() || inst->isTerminator()
                    || llvm::isa< llvm::PHINode >(inst))
                {
                    continue;
                }
                const bool unread = llvm::all_of(inst->users(), [&](llvm::User *user) {
                    auto *reader = llvm::dyn_cast< llvm::Instruction >(user);
                    return reader != nullptr && dead.contains(reader);
                });
                if (!unread) {
                    continue;
                }
                dead.insert(inst);
                for (llvm::Value *operand : inst->operands()) {
                    pending.push_back(operand);
                }
            }
        }

        // A `select` reads an arm only where its condition says it does, so the
        // arm may be read with that said. In `c ? a : b`, a `select` on `c`
        // inside `a` is its true arm. Where `c` tests the sign of a value, every
        // value with the same sign bit (`SignBitOf`: the same exclusive or of the
        // same values) has its sign known in each arm: `x & INT_MAX` is `x` in
        // the arm where `x` is not negative, `x & INT_MIN` is a constant,
        // `abs(x)` is `x` or `0 - x`, and a `select` on another test of that sign
        // takes its arm.
        //
        // That is how a product is split by the sign of what it multiplies:
        // `x <s 0 ? -((x <s 0 ? -x : x & INT_MAX) * k) : (x <s 0 ? -x : x & INT_MAX) * k`
        // is `x * k` on either side, and each arm read under its condition says
        // so. Read with the condition a free variable, the false arm is
        // `(x & INT_MAX) * k`, which no rewrite of the tree relates to the true
        // one, and with the condition put back the proof relates products the
        // solver has to bit-blast. A negation of a product by a constant is
        // taken into the constant as it is read, and the two arms build the
        // same operation once, so arms that come to the same product are the
        // same value and the `select` goes.
        //
        // An operation over a `select` is read the same way, once under each
        // value of the `select`'s condition, and replaced when both readings come
        // to the same value: `(c ? -k : k) * abs(x)`, with `c` the sign of `x`,
        // is `x * k` either way.
        //
        // A value read again is equal to the one read wherever the condition
        // holds, so the `select` computes what it did; nothing undefined is taken
        // for the same value twice: the condition and the values whose signs it
        // fixes must never be `undef`. What is read replaces what was only when
        // that does not add instructions - with `shared`
        // (`unblock_shared_values`), no more than the arms read as the `select`
        // reads them, what other readers keep counted as if they did not.
        bool ReadArmsUnderTheirCondition(llvm::Function &f, bool shared) {
            llvm::SmallVector< llvm::WeakVH, 32 > roots;
            for (auto &inst : llvm::instructions(f)) {
                if (!inst.getType()->isIntegerTy() || inst.getType()->getIntegerBitWidth() == 1) {
                    continue;
                }
                const bool select = llvm::isa< llvm::SelectInst >(inst)
                    && inst.getOperand(0)->getType()->isIntegerTy(1);
                const bool over_select = !llvm::isa< llvm::SelectInst >(inst) && !llvm::isa< llvm::PHINode >(inst)
                    && llvm::any_of(inst.operands(), [](const llvm::Use &use) {
                           const auto *operand = llvm::dyn_cast< llvm::SelectInst >(use.get());
                           return operand != nullptr && operand->getCondition()->getType()->isIntegerTy(1);
                       });
                if (select || over_select) {
                    roots.emplace_back(&inst);
                }
            }
            const llvm::SimplifyQuery query(f.getParent()->getDataLayout());
            llvm::SmallPtrSet< const llvm::Value *, 32 > never_undef;
            const auto forget = [&](llvm::Value *value) { never_undef.erase(value); };
            bool changed = false;
            for (const llvm::WeakVH &handle : roots) {
                auto *root = llvm::dyn_cast_or_null< llvm::Instruction >(handle);
                if (root == nullptr) {
                    continue;
                }
                auto *select    = llvm::dyn_cast< llvm::SelectInst >(root);
                llvm::Value *condition = nullptr;
                if (select != nullptr) {
                    condition = select->getCondition();
                } else {
                    for (llvm::Value *operand : root->operands()) {
                        if (auto *inner = llvm::dyn_cast< llvm::SelectInst >(operand);
                            inner != nullptr && inner->getCondition()->getType()->isIntegerTy(1))
                        {
                            condition = inner->getCondition();
                            break;
                        }
                    }
                }
                if (condition == nullptr || !NeverUndef(condition, never_undef)) {
                    continue;
                }
                ArmFacts facts;
                facts.condition = condition;
                if (const auto test = SignTest(condition)) {
                    SignBit sign = SignBitOf(test->first);
                    if (llvm::all_of(sign.atoms, [&](const llvm::Value *atom) {
                            return NeverUndef(atom, never_undef);
                        }))
                    {
                        facts.sign_atoms  = sign.atoms;
                        facts.sign_parity = test->second != sign.flip;
                    }
                }
                ArmFacts if_true     = facts;
                ArmFacts if_false    = facts;
                if_true.taken        = true;
                if_false.sign_parity = !facts.sign_parity;
                ArmBuilds builds(*root, query);
                ArmReader read_true(if_true, builds);
                ArmReader read_false(if_false, builds);

                llvm::Value *old_true  = select != nullptr ? select->getTrueValue() : root;
                llvm::Value *old_false = select != nullptr ? select->getFalseValue() : root;
                llvm::Value *new_true  = read_true.Read(old_true);
                llvm::Value *new_false = read_false.Read(old_false);
                const bool same        = new_true == new_false;

                auto &built            = builds.built;
                const auto drop_unread = [&] {
                    for (auto it = built.rbegin(); it != built.rend(); ++it) {
                        if ((*it)->use_empty()) {
                            forget(*it);
                            (*it)->eraseFromParent();
                            *it = nullptr;
                        }
                    }
                    llvm::erase(built, nullptr);
                };
                // An operation over a `select` is replaced only by one value; a
                // `select` takes new arms, or the one value both arms came to.
                const bool unchanged = select != nullptr ? new_true == old_true && new_false == old_false
                                                         : !same || new_true == root;
                if (unchanged) {
                    drop_unread();
                    continue;
                }
                llvm::SmallVector< std::pair< llvm::Use *, llvm::Value * >, 8 > rewritten;
                const auto rewrite = [&](llvm::Use &use, llvm::Value *now) {
                    rewritten.emplace_back(&use, use.get());
                    use.set(now);
                };
                if (same) {
                    for (llvm::Use &use : llvm::make_early_inc_range(root->uses())) {
                        rewrite(use, new_true);
                    }
                } else {
                    rewrite(select->getOperandUse(1), new_true);
                    rewrite(select->getOperandUse(2), new_false);
                }
                drop_unread();
                llvm::SmallPtrSet< llvm::Instruction *, 16 > dead;
                if (same) {
                    CollectDead(root, dead);
                }
                CollectDead(old_true, dead);
                CollectDead(old_false, dead);
                size_t at_stake = dead.size();
                if (shared) {
                    llvm::SmallPtrSet< const llvm::Instruction *, 16 > rewritten_insts;
                    read_true.Rewritten(rewritten_insts);
                    read_false.Rewritten(rewritten_insts);
                    at_stake = std::max(at_stake, static_cast< size_t >(rewritten_insts.size()));
                }
                if (built.size() > at_stake) {
                    for (auto it = rewritten.rbegin(); it != rewritten.rend(); ++it) {
                        it->first->set(it->second);
                    }
                    drop_unread();
                    continue;
                }
                if (DetectDebug()) {
                    llvm::errs() << "cobra: read under its condition " << *root << " (" << built.size()
                                 << " built, " << dead.size() << " dead)\n";
                }
                if (same) {
                    llvm::RecursivelyDeleteTriviallyDeadInstructions(root, nullptr, nullptr, forget);
                } else {
                    llvm::RecursivelyDeleteTriviallyDeadInstructions(old_true, nullptr, nullptr, forget);
                    llvm::RecursivelyDeleteTriviallyDeadInstructions(old_false, nullptr, nullptr, forget);
                }
                changed = true;
            }
            return changed;
        }

#ifdef COBRA_HAS_Z3
        // A change of variable that takes products out of a question.
        //
        // A variable read only as `v * k`, for constants `k` one of which, `p`,
        // is odd, is `w * p^-1` for `w = v * p`. A product by an odd constant
        // maps the words one to one, so a statement holds for every `v` exactly
        // when it holds for every `w`, and over `w` each `v * k` is
        // `w * (k * p^-1)`: `w` itself, `-w`, or a product by a constant. A value
        // `m = x * P` that is also computed as `x * -P` (InstCombine's form of
        // `-m`) is then one word read twice, and the solver no longer has to
        // relate two products it bit-blasts. The variables of a question are
        // words of the full width, never narrowed, so the map is one to one
        // over all of them. (`struct ProductVariable` is defined above `VerifyCandidate`.)

        // The inverse of an odd `a` modulo 2^bitwidth: each Newton step doubles
        // the low bits that are right, and `a` is its own inverse modulo 8.
        uint64_t OddInverse(uint64_t a, uint32_t bitwidth) {
            uint64_t x = a;
            for (int step = 0; step < 5; ++step) {
                x *= 2 - a * x;
            }
            return x & Bitmask(bitwidth);
        }

        // The constant `e` multiplies the variable `var` by, when `e` is that
        // product.
        std::optional< uint64_t > ProductFactor(const Expr &e, uint32_t var) {
            if (e.kind != Expr::Kind::kMul || e.children.size() != 2) {
                return std::nullopt;
            }
            for (size_t side = 0; side < 2; ++side) {
                const Expr &operand = *e.children[side];
                const Expr &other   = *e.children[1 - side];
                if (operand.kind == Expr::Kind::kVariable && operand.var_index == var
                    && other.kind == Expr::Kind::kConstant)
                {
                    return other.constant_val;
                }
            }
            return std::nullopt;
        }

        // Whether `e` reads `var` only as an operand of products with
        // constants; the constants are collected.
        bool ReadOnlyInProducts(const Expr &e, uint32_t var, llvm::SmallVectorImpl< uint64_t > &factors) {
            if (const auto factor = ProductFactor(e, var)) {
                factors.push_back(*factor);
                return true;
            }
            if (e.kind == Expr::Kind::kVariable) {
                return e.var_index != var;
            }
            return llvm::all_of(e.children, [&](const std::unique_ptr< Expr > &child) {
                return ReadOnlyInProducts(*child, var, factors);
            });
        }

        // The variables of `e`, of the first `vars`, the change applies to.
        std::vector< ProductVariable > ProductVariables(const Expr &e, size_t vars) {
            std::vector< ProductVariable > result;
            for (uint32_t var = 0; var < vars; ++var) {
                llvm::SmallVector< uint64_t, 4 > factors;
                if (!ReadOnlyInProducts(e, var, factors)) {
                    continue;
                }
                const auto *odd = llvm::find_if(factors, [](uint64_t k) { return (k & 1) != 0; });
                if (odd != factors.end()) {
                    result.push_back({ var, *odd });
                }
            }
            return result;
        }

        // `e` read over `w = var * p`, with `inverse` the inverse of `p`.
        std::unique_ptr< Expr > OverProduct(const Expr &e, uint32_t var, uint64_t inverse, uint32_t bitwidth) {
            if (const auto factor = ProductFactor(e, var)) {
                const uint64_t mask = Bitmask(bitwidth);
                const uint64_t k    = (*factor * inverse) & mask;
                if (k == 1) {
                    return Expr::Variable(var);
                }
                if (k == mask) {
                    return Expr::Negate(Expr::Variable(var));
                }
                return Expr::Mul(Expr::Constant(k), Expr::Variable(var));
            }
            auto node = CloneNode(e);
            for (const auto &child : e.children) {
                node->children.push_back(OverProduct(*child, var, inverse, bitwidth));
            }
            return node;
        }

        std::unique_ptr< Expr >
        OverProducts(const Expr &e, const std::vector< ProductVariable > &changed, uint32_t bitwidth) {
            auto result = CloneExpr(e);
            for (const auto &change : changed) {
                result = OverProduct(*result, change.var, OddInverse(change.factor, bitwidth), bitwidth);
            }
            return result;
        }

        bool ProvedEqual(
            const Expr &lhs, const Expr &rhs, const std::vector< std::string > &var_names, uint32_t bitwidth,
            const CobraPassOptions &options
        ) {
            if (ProveEqualByRingNormalForm(lhs, rhs, bitwidth)) {
                return true;
            }
            if (options.constant_product_reading != ConstantProductReading::kLinear) {
                const auto both    = Expr::BitwiseXor(CloneExpr(lhs), CloneExpr(rhs));
                const auto changed = ProductVariables(*both, var_names.size());
                if (!changed.empty()) {
                    const auto ol = OverProducts(lhs, changed, bitwidth);
                    const auto or_ = OverProducts(rhs, changed, bitwidth);
                    if (ProveEqualByRingNormalForm(*ol, *or_, bitwidth)) {
                        return true;
                    }
                    const auto proof = VerifyExprsWithStrategy(*ol, *or_, var_names, bitwidth, options.z3_settings);
                    if (!proof.unknown) {
                        return proof.equivalent;
                    }
                }
            }
            const auto direct = VerifyExprsWithStrategy(lhs, rhs, var_names, bitwidth, options.z3_settings);
            return direct.equivalent && !direct.unknown;
        }

        // The fingerprint of the tree a comparison was last read over
        // (`ReadComparisonsAsEqualities`), kept on the comparison so that a run
        // over an unchanged tree asks nothing.
        constexpr const char *kEqualityReadMD = "cobra.equality";

        uint64_t EqualityReadKey(const MbaFingerprint &fp, uint64_t tag) {
            uint64_t key = 1469598103934665603ULL;
            for (const uint64_t part : { fp.structure, uint64_t{ fp.depth }, uint64_t{ fp.num_vars }, tag }) {
                key = (key ^ part) * 1099511628211ULL;
            }
            return key;
        }

        // `value <predicate> k`, as an `Expr` that is 0 or 1.
        std::unique_ptr< Expr > ComparedWith(const Expr &tree, llvm::CmpInst::Predicate predicate, uint64_t k) {
            auto value        = CloneExpr(tree);
            auto other        = Expr::Constant(k);
            const auto negate = [](std::unique_ptr< Expr > e) {
                return Expr::BitwiseXor(std::move(e), Expr::Constant(1));
            };
            switch (predicate) { // NOLINT(hicpp-multiway-paths-covered)
                case llvm::CmpInst::ICMP_EQ:
                    return Expr::CmpEq(std::move(value), std::move(other));
                case llvm::CmpInst::ICMP_NE:
                    return negate(Expr::CmpEq(std::move(value), std::move(other)));
                case llvm::CmpInst::ICMP_ULT:
                    return Expr::CmpUlt(std::move(value), std::move(other));
                case llvm::CmpInst::ICMP_UGT:
                    return Expr::CmpUlt(std::move(other), std::move(value));
                case llvm::CmpInst::ICMP_ULE:
                    return negate(Expr::CmpUlt(std::move(other), std::move(value)));
                case llvm::CmpInst::ICMP_UGE:
                    return negate(Expr::CmpUlt(std::move(value), std::move(other)));
                case llvm::CmpInst::ICMP_SLT:
                    return Expr::CmpSlt(std::move(value), std::move(other));
                case llvm::CmpInst::ICMP_SGT:
                    return Expr::CmpSlt(std::move(other), std::move(value));
                case llvm::CmpInst::ICMP_SLE:
                    return negate(Expr::CmpSlt(std::move(other), std::move(value)));
                case llvm::CmpInst::ICMP_SGE:
                    return negate(Expr::CmpSlt(std::move(value), std::move(other)));
                default:
                    return nullptr;
            }
        }

        // Where `a - b` is zero - `b` the constant `k` when it is null - when the
        // difference is affine in the one value with an odd slope: interpolated
        // from its values at 0 and 1, and checked at a few more. An equality a
        // protector disguises is often linear in what it tests - `(h ^ c) + 1 ==
        // -2 * (h & c)` is `h + c + 1 == 0` - and turns where none of its
        // constants is. It is only a point to ask about: the solver decides.
        std::optional< uint64_t > AffineZero(const Expr &a, const Expr *b, uint64_t k, uint32_t bw) {
            const uint64_t mask = Bitmask(bw);
            std::vector< uint64_t > values(1);
            const auto difference = [&](uint64_t x) {
                values[0]            = x & mask;
                const uint64_t right = b != nullptr ? EvalExpr(*b, values, bw) : k;
                return (EvalExpr(a, values, bw) - right) & mask;
            };
            const uint64_t c0 = difference(0);
            const uint64_t c1 = (difference(1) - c0) & mask;
            if ((c1 & 1) == 0) {
                return std::nullopt;
            }
            for (const uint64_t x : { uint64_t{ 2 }, uint64_t{ 0x5DEECE66DULL }, mask, mask >> 1 }) {
                if (difference(x) != ((c0 + c1 * x) & mask)) {
                    return std::nullopt;
                }
            }
            return ((~c0 + 1) * OddInverse(c1, bw)) & mask;
        }

        // The masked equality a condition over one value is, when it is one: true (or
        // false) exactly when `x & m == k`. Read off the condition: its rare value - the one
        // it takes for fewer of a few random inputs - is found at one of `candidates` or at a
        // corner of the word, and each bit of that point is flipped: a bit whose flip keeps
        // the rare value is one the condition ignores. The bits that change it are `m`, the
        // point's bits under them `k`. `(x & 0x7fff...) != 0` written as `x >s (x & (x - 1))`
        // is read this way, and so is a single equality (`m` all ones). Only a candidate: the
        // solver decides.
        struct MaskedEquality {
            uint64_t mask  = 0;
            uint64_t value = 0;
            bool equal     = true; // the condition is `(x & mask) == value`, else `!=`
        };

        std::optional< MaskedEquality > ReadMaskedEquality(
            const Expr &condition, llvm::ArrayRef< uint64_t > candidates, uint32_t bw, std::mt19937_64 &random
        ) {
            const uint64_t mask = Bitmask(bw);
            std::vector< uint64_t > values(1);
            const auto holds = [&](uint64_t x) {
                values[0] = x & mask;
                return EvalExpr(condition, values, bw) != 0;
            };
            unsigned trues = 0;
            for (int probe = 0; probe < 64; ++probe) {
                trues += holds(random()) ? 1 : 0;
            }
            const bool common = trues * 2 >= 64;
            llvm::SmallVector< uint64_t, 24 > tried(candidates.begin(), candidates.end());
            const uint64_t top = uint64_t{ 1 } << (bw - 1);
            for (const uint64_t corner : { uint64_t{ 0 }, uint64_t{ 1 }, mask, top, top - 1 }) {
                tried.push_back(corner);
            }
            std::optional< uint64_t > rare;
            for (const uint64_t point : tried) {
                if (holds(point) != common) {
                    rare = point & mask;
                    break;
                }
            }
            if (!rare) {
                return std::nullopt;
            }
            MaskedEquality reading;
            for (uint32_t bit = 0; bit < bw; ++bit) {
                if (holds(*rare ^ (uint64_t{ 1 } << bit)) == common) {
                    reading.mask |= uint64_t{ 1 } << bit;
                }
            }
            reading.value = *rare & reading.mask;
            reading.equal = !common;
            return reading;
        }

        // A comparison of a tree over two values with a constant, true exactly on
        // one line of them - `a - b == p` or `a + b == p` - is that equality.
        // `f - l == 32` is tested as `(f - l - 32) | ((l + 32) - f)` with `f - l`
        // and `l - f` computed apart, so the tree reads nothing twice and no cut
        // makes it a tree over one value. The lines are those through the
        // constants the tree is built from, as for one value, and the one where a
        // tree affine in the two values meets the constant: `(c - l) + f == k` is
        // `f - l == k - c`, with `c` the tree at the origin - which no constant of
        // it is, and which a constant term shared with another comparison keeps
        // from folding in front of it (`c - l` read by two tests is no `add` with
        // a constant to either of them). Each is evaluated
        // at points on it and off it, and only one that fits is asked of the
        // solver. The comparison is written over the difference or sum the tree
        // computes, or one built beside it.
        bool ReadComparisonAsLine(
            llvm::ICmpInst *cmp, const MBACandidate &reading, const Expr &condition, uint64_t k,
            const llvm::DominatorTree &dominators, const CobraPassOptions &options, std::mt19937_64 &random
        ) {
            const uint32_t bw   = reading.bitwidth;
            const uint64_t mask = Bitmask(bw);
            auto *first         = reading.leaf_values[0];
            auto *second        = reading.leaf_values[1];
            if (!first->getType()->isIntegerTy(bw) || !second->getType()->isIntegerTy(bw)) {
                return false;
            }
            if (const auto *first_inst = llvm::dyn_cast< llvm::Instruction >(first);
                first_inst != nullptr && !dominators.dominates(first_inst, cmp))
            {
                return false;
            }
            if (const auto *second_inst = llvm::dyn_cast< llvm::Instruction >(second);
                second_inst != nullptr && !dominators.dominates(second_inst, cmp))
            {
                return false;
            }
            if ((reading.spans_freeze || reading.spans_select)
                && (!llvm::isGuaranteedNotToBePoison(first) || !llvm::isGuaranteedNotToBePoison(second)))
            {
                return false;
            }
            llvm::SmallVector< uint64_t, 16 > points;
            const auto offer = [&](uint64_t v) {
                v &= mask;
                if (points.size() < 16 && !llvm::is_contained(points, v)) {
                    points.push_back(v);
                }
            };
            offer(k);
            offer(~k + 1);
            std::vector< uint64_t > values(2, 0);
            const uint64_t meets = (k - EvalExpr(*reading.expr, values, bw)) & mask;
            offer(meets);
            offer(~meets + 1);
            for (const auto *ti : reading.tree) {
                for (const auto &operand : ti->operands()) {
                    if (const auto *c = llvm::dyn_cast< llvm::ConstantInt >(operand.get());
                        c != nullptr && c->getBitWidth() <= 64)
                    {
                        const uint64_t v = static_cast< uint64_t >(c->getValue().getSExtValue());
                        offer(v);
                        offer(~v + 1);
                    }
                }
            }
            const auto line = [&](bool sum, uint64_t a, uint64_t b) { return (sum ? a + b : a - b) & mask; };
            for (const bool sum : { false, true }) {
                for (const uint64_t point : points) {
                    // Which of `==` and `!=` the comparison is on the line, if
                    // either: the same at every point of it, the other off it.
                    std::optional< bool > unequal;
                    bool fits = true;
                    for (int probe = 0; probe < 16 && fits; ++probe) {
                        values[1] = random() & mask;
                        values[0] = (sum ? point - values[1] : point + values[1]) & mask;
                        const bool on = EvalExpr(condition, values, bw) != 0;
                        if (!unequal.has_value()) {
                            unequal = !on;
                        }
                        fits = on != *unequal;
                    }
                    for (int probe = 0; probe < 16 && fits; ++probe) {
                        values[0] = random() & mask;
                        values[1] = random() & mask;
                        if (line(sum, values[0], values[1]) == point) {
                            continue;
                        }
                        fits = (EvalExpr(condition, values, bw) != 0) == *unequal;
                    }
                    if (!fits) {
                        continue;
                    }
                    auto form = sum ? Expr::Add(Expr::Variable(0), Expr::Variable(1))
                                    : Expr::Add(Expr::Variable(0), Expr::Negate(Expr::Variable(1)));
                    auto test = Expr::CmpEq(std::move(form), Expr::Constant(point));
                    if (*unequal) {
                        test = Expr::BitwiseXor(std::move(test), Expr::Constant(1));
                    }
                    const auto proof =
                        VerifyExprsWithStrategy(condition, *test, reading.var_names, bw, options.z3_settings);
                    if (!proof.equivalent || proof.unknown) {
                        continue;
                    }
                    // The value on the line, as the tree computes it if it does:
                    // `first - second`, `second - first` against `-point`, or the sum.
                    llvm::BinaryOperator *computed = nullptr;
                    uint64_t at                    = point;
                    for (auto *ti : reading.tree) {
                        auto *op = llvm::dyn_cast< llvm::BinaryOperator >(ti);
                        if (op == nullptr || computed != nullptr || !dominators.dominates(op, cmp)) {
                            continue;
                        }
                        const bool forward = op->getOperand(0) == first && op->getOperand(1) == second;
                        const bool reverse = op->getOperand(0) == second && op->getOperand(1) == first;
                        if (sum && op->getOpcode() == llvm::Instruction::Add && (forward || reverse)) {
                            computed = op;
                        } else if (!sum && op->getOpcode() == llvm::Instruction::Sub && (forward || reverse)) {
                            computed = op;
                            at       = forward ? point : (~point + 1) & mask;
                        }
                    }
                    llvm::IRBuilder<> builder(cmp);
                    llvm::Value *value = computed;
                    if (computed != nullptr) {
                        computed->dropPoisonGeneratingFlags();
                    } else {
                        value = sum ? builder.CreateAdd(first, second, "cobra.line")
                                    : builder.CreateSub(first, second, "cobra.line");
                    }
                    auto *replacement = builder.CreateICmp(
                        *unequal ? llvm::CmpInst::ICMP_NE : llvm::CmpInst::ICMP_EQ, value,
                        llvm::ConstantInt::get(first->getType(), at), "cobra.equality"
                    );
                    if (DetectDebug()) {
                        llvm::errs() << "cobra: equality on a line " << *cmp << " -> " << *replacement << "\n";
                    }
                    cmp->replaceAllUsesWith(replacement);
                    replacement->takeName(cmp);
                    llvm::RecursivelyDeleteTriviallyDeadInstructions(cmp);
                    return true;
                }
            }
            return false;
        }

        // A comparison of a tree over one value with a constant, true for exactly
        // one value of it, is the equality with that value; false for exactly one,
        // the inequality. Protectors compare a value with a constant this way so
        // that no `icmp eq` shows it: `(x - k) | (k - x)` has a clear sign bit
        // exactly when `x == k`, the lowest set bit of `(x + k) & (-k - x)` is zero
        // exactly when `x == -k`, and either is tested through a `select`, a
        // `smax` or a decrement. The value under the comparison is no simpler as
        // a word, and an `i1` is no root of the search, so neither reading of the
        // tree folds it.
        //
        // The value the test turns at cannot be found by probing - an equality
        // turns at one input of the whole range - and is not searched for either:
        // it is one of the constants the tree is built from, or its negation or
        // complement, or the constant compared with (or its negation or complement:
        // `((2 * h) | c) ^ h == k` holds exactly at `h == ~k`), or where the tested
        // value meets the one it is
        // compared with when their difference is affine in `x` (`AffineZero`). Each
        // is asked of the solver, as an
        // equivalence of the comparison with `x == v` (and `x != v`) over every
        // value of `x`, and the comparison is rewritten only on that proof. A tree
        // over more than one value is read again with what it reads more than once
        // held whole (`SharedCutMbaCandidate`), which is how `(f - l - 32) |
        // (32 - (f - l))` is a test of the one value `f - l`.
        bool ReadComparisonsAsEqualities(
            llvm::Function &f, const llvm::DominatorTree &dominators, const CobraPassOptions &options,
            uint64_t options_tag, const DemandedMaskFn &demanded
        ) {
            if (!options.z3_verify) {
                return false;
            }
            llvm::SmallVector< llvm::WeakVH, 32 > comparisons;
            for (auto &inst : llvm::instructions(f)) {
                if (auto *cmp = llvm::dyn_cast< llvm::ICmpInst >(&inst)) {
                    if (options.active_blocks != nullptr
                        && !options.active_blocks->contains(cmp->getParent()))
                    {
                        continue;
                    }
                    comparisons.emplace_back(cmp);
                }
            }
            if (comparisons.empty()) {
                return false;
            }
            // A reading of its own, so that a root the search already turned down
            // is collected again - and one of its own since the affine turning
            // point and the masked equalities, so that a comparison read before
            // them is read again.
            const uint64_t tag = options_tag ^ 0x45514C5245414449ULL;
            auto cmp_fast_key = [tag](const llvm::ICmpInst *cmp) -> std::optional< uint64_t > {
                uint64_t h = tag ^ (static_cast< uint64_t >(cmp->getPredicate()) << 48) ^ 0xA5A5A5A55A5A5A5AULL;
                const auto mix = [&](uint64_t v) {
                    h ^= v + 0x9E3779B97F4A7C15ULL + (h << 6) + (h >> 2);
                };
                llvm::SmallVector< const llvm::Value *, 32 > work{ cmp->getOperand(0), cmp->getOperand(1) };
                llvm::DenseMap< const llvm::Value *, uint32_t > seen;
                uint32_t next_id = 0;
                unsigned budget = 48;
                while (!work.empty()) {
                    if (budget == 0) {
                        return std::nullopt;
                    }
                    --budget;
                    const llvm::Value *v = work.pop_back_val();
                    if (v == nullptr) {
                        mix(0);
                        continue;
                    }
                    if (const auto *ci = llvm::dyn_cast< llvm::ConstantInt >(v)) {
                        mix(0x10000000ULL | ci->getBitWidth());
                        const auto &ap = ci->getValue();
                        for (unsigned w = 0; w < ap.getNumWords(); ++w) {
                            mix(ap.getRawData()[w]);
                        }
                        continue;
                    }
                    auto [it, inserted] = seen.try_emplace(v, next_id + 1);
                    if (inserted) {
                        ++next_id;
                    }
                    mix(0x20000000ULL | it->second);
                    if (!inserted) {
                        continue;
                    }
                    mix(static_cast< uint64_t >(v->getValueID())
                        | (static_cast< uint64_t >(v->getType()->getScalarSizeInBits()) << 16));
                    if (const auto *arg = llvm::dyn_cast< llvm::Argument >(v)) {
                        mix(0x30000000ULL | arg->getArgNo());
                    } else if (const auto *inst = llvm::dyn_cast< llvm::Instruction >(v)) {
                        // Never stamp a fast key when the expression reaches a PHI or call/intrinsic
                        // (e.g. `fshl`, `bswap`, `abs`), because upstream simplifications below them
                        // can collapse the comparison to 1 variable on a later pass run.
                        if (llvm::isa< llvm::PHINode, llvm::CallBase >(inst)) {
                            return std::nullopt;
                        }
                        mix(static_cast< uint64_t >(inst->getOpcode()) | (static_cast< uint64_t >(inst->getNumUses()) << 16)
                            | (static_cast< uint64_t >(inst->getNumOperands()) << 40));
                        if (llvm::isa< llvm::BinaryOperator, llvm::CastInst, llvm::SelectInst, llvm::FreezeInst >(inst)) {
                            for (const llvm::Value *op : inst->operands()) {
                                work.push_back(op);
                            }
                        } else {
                            // Deterministic 1-hop fingerprint for leaf instructions (e.g. loads).
                            for (const llvm::Value *op : inst->operands()) {
                                if (const auto *ci = llvm::dyn_cast< llvm::ConstantInt >(op)) {
                                    mix(ci->getLimitedValue());
                                } else if (const auto *op_arg = llvm::dyn_cast< llvm::Argument >(op)) {
                                    mix(0x40000000ULL | op_arg->getArgNo());
                                } else if (op != nullptr) {
                                    auto [oit, oins] = seen.try_emplace(op, next_id + 1);
                                    if (oins) {
                                        ++next_id;
                                    }
                                    mix(0x50000000ULL | oit->second);
                                }
                            }
                        }
                    }
                }
                return h;
            };
            std::mt19937_64 random(0x4C494E4553ULL);
            bool changed = false;
            for (const llvm::WeakVH &handle : comparisons) {
                auto *cmp = llvm::dyn_cast_or_null< llvm::ICmpInst >(handle);
                if (cmp == nullptr || cmp->use_empty() || !dominators.isReachableFromEntry(cmp->getParent())) {
                    continue;
                }
                const std::optional< uint64_t > fast_key = cmp_fast_key(cmp);
                if (fast_key.has_value()) {
                    if (auto *node = cmp->getMetadata(kEqualityReadMD); node != nullptr && node->getNumOperands() == 1) {
                        if (auto *seen = llvm::mdconst::dyn_extract< llvm::ConstantInt >(node->getOperand(0));
                            seen != nullptr && seen->getZExtValue() == *fast_key)
                        {
                            continue;
                        }
                    }
                }
                const auto mark_cmp_fast_done = [&] {
                    if (!fast_key.has_value()) {
                        return;
                    }
                    cmp->setMetadata(
                        kEqualityReadMD,
                        llvm::MDNode::get(
                            cmp->getContext(),
                            { llvm::ConstantAsMetadata::get(
                                llvm::ConstantInt::get(llvm::Type::getInt64Ty(cmp->getContext()), *fast_key)
                            ) }
                        )
                    );
                };
                auto predicate = cmp->getPredicate();
                auto *constant = llvm::dyn_cast< llvm::ConstantInt >(cmp->getOperand(1));
                auto *tested   = llvm::dyn_cast< llvm::Instruction >(cmp->getOperand(0));
                if (constant == nullptr) {
                    constant  = llvm::dyn_cast< llvm::ConstantInt >(cmp->getOperand(0));
                    tested    = llvm::dyn_cast< llvm::Instruction >(cmp->getOperand(1));
                    predicate = llvm::CmpInst::getSwappedPredicate(predicate);
                }
                // Two trees tested for equality are their exclusive or tested
                // against zero: `(y & -y) == -(y & (y - 1))` is `y == 0`. Read
                // through a difference built for the question and taken away
                // after it, with what the comparison read when it is rewritten.
                llvm::Instruction *difference = nullptr;
                const auto drop_difference    = llvm::make_scope_exit([&] {
                    if (difference != nullptr) {
                        llvm::RecursivelyDeleteTriviallyDeadInstructions(difference);
                    }
                });
                if (constant == nullptr && cmp->isEquality() && cmp->getOperand(0)->getType()->isIntegerTy()
                    && llvm::isa< llvm::Instruction >(cmp->getOperand(0))
                    && llvm::isa< llvm::Instruction >(cmp->getOperand(1)))
                {
                    difference = llvm::BinaryOperator::CreateXor(
                        cmp->getOperand(0), cmp->getOperand(1), "cobra.difference", cmp
                    );
                    tested    = difference;
                    constant  = llvm::ConstantInt::get(llvm::cast< llvm::IntegerType >(difference->getType()), 0);
                    predicate = cmp->getPredicate();
                }
                // Two trees in any other comparison are read as the 0 or 1 it yields, tested
                // against zero: what that reading can be rewritten to is a masked equality of
                // the one value both are over (`ReadMaskedEquality`).
                llvm::Instruction *yielded = nullptr;
                if (constant == nullptr && difference == nullptr && !cmp->isEquality()
                    && cmp->getOperand(0)->getType()->isIntegerTy()
                    && (llvm::isa< llvm::Instruction >(cmp->getOperand(0))
                        || llvm::isa< llvm::Instruction >(cmp->getOperand(1))))
                {
                    yielded = cmp->clone();
                    yielded->insertBefore(cmp);
                    difference = llvm::CastInst::CreateZExtOrBitCast(
                        yielded, cmp->getOperand(0)->getType(), "cobra.condition", cmp
                    );
                    tested    = difference;
                    constant  = llvm::ConstantInt::get(llvm::cast< llvm::IntegerType >(difference->getType()), 0);
                    predicate = llvm::CmpInst::ICMP_NE;
                }
                if (constant == nullptr || tested == nullptr || !tested->getType()->isIntegerTy()
                    || tested->getType()->getIntegerBitWidth() > 64)
                {
                    mark_cmp_fast_done();
                    continue;
                }
                auto candidates = ExpandMbaCandidate(
                    { tested }, 1, 2, tag, options.cost_model, options.max_tree_nodes, demanded
                );
                const MBACandidate *reading = nullptr;
                std::vector< MBACandidate > shared;
                for (const auto &candidate : candidates) {
                    if (candidate.root == tested && candidate.node_limit == 0) {
                        reading = &candidate;
                        break;
                    }
                }
                // The whole tree, when it reads two values: a line of them may
                // be what the comparison tests (`ReadComparisonAsLine`).
                const MBACandidate *pair = reading != nullptr && reading->expr != nullptr
                        && reading->var_names.size() == 2 && reading->leaf_values.size() == 2
                        && reading->tree.size() >= 2
                    ? reading
                    : nullptr;
                if (reading != nullptr && reading->var_names.size() != 1) {
                    shared = SharedCutMbaCandidate(
                        *reading, 1, 1, options.max_shared_cuts, tag, options.cost_model,
                        options.max_tree_nodes, demanded
                    );
                    reading = nullptr;
                    for (const auto &candidate : shared) {
                        if (candidate.root == tested && candidate.var_names.size() == 1) {
                            reading = &candidate;
                            break;
                        }
                    }
                }
                // A tree of one instruction is the comparison already - but for a
                // product by an odd constant other than one: `x * P == k` is
                // `x == k * P^-1`, which InstCombine leaves as it is.
                const auto scaled = [](const MBACandidate &candidate) {
                    const auto factor = ProductFactor(*candidate.expr, 0);
                    return factor.has_value() && (*factor & 1) != 0 && *factor != 1;
                };
                if (reading == nullptr || reading->expr == nullptr || reading->var_names.size() != 1
                    || (reading->tree.size() < 2 && !(reading->tree.size() == 1 && scaled(*reading)))
                    || reading->leaf_values.size() != 1)
                {
                    if (pair == nullptr) {
                        mark_cmp_fast_done();
                        continue;
                    }
                    const uint64_t key = EqualityReadKey(pair->fingerprint, tag ^ 2);
                    if (auto *node = cmp->getMetadata(kEqualityReadMD);
                        node != nullptr && node->getNumOperands() == 1)
                    {
                        if (auto *seen = llvm::mdconst::dyn_extract< llvm::ConstantInt >(node->getOperand(0));
                            seen != nullptr && seen->getZExtValue() == key)
                        {
                            continue;
                        }
                    }
                    cmp->setMetadata(
                        kEqualityReadMD,
                        llvm::MDNode::get(
                            cmp->getContext(),
                            { llvm::ConstantAsMetadata::get(
                                llvm::ConstantInt::get(llvm::Type::getInt64Ty(cmp->getContext()), key)
                            ) }
                        )
                    );
                    const uint64_t pair_k =
                        constant->getValue().zextOrTrunc(64).getZExtValue() & Bitmask(pair->bitwidth);
                    if (auto condition = ComparedWith(*pair->expr, predicate, pair_k);
                        condition != nullptr
                        && ReadComparisonAsLine(cmp, *pair, *condition, pair_k, dominators, options, random))
                    {
                        changed = true;
                    }
                    continue;
                }
                auto *leaf = reading->leaf_values.front();
                if (!leaf->getType()->isIntegerTy()) {
                    continue;
                }
                if (const auto *leaf_inst = llvm::dyn_cast< llvm::Instruction >(leaf);
                    leaf_inst != nullptr && !dominators.dominates(leaf_inst, cmp))
                {
                    continue;
                }
                if ((reading->spans_freeze || reading->spans_select) && !llvm::isGuaranteedNotToBePoison(leaf)) {
                    continue;
                }
                const uint64_t key = EqualityReadKey(reading->fingerprint, tag);
                if (auto *node = cmp->getMetadata(kEqualityReadMD); node != nullptr && node->getNumOperands() == 1) {
                    if (auto *seen = llvm::mdconst::dyn_extract< llvm::ConstantInt >(node->getOperand(0));
                        seen != nullptr && seen->getZExtValue() == key)
                    {
                        continue;
                    }
                }
                cmp->setMetadata(
                    kEqualityReadMD,
                    llvm::MDNode::get(
                        cmp->getContext(),
                        { llvm::ConstantAsMetadata::get(
                            llvm::ConstantInt::get(llvm::Type::getInt64Ty(cmp->getContext()), key)
                        ) }
                    )
                );

                const uint32_t bw   = reading->bitwidth;
                const uint64_t mask = Bitmask(bw);
                const uint64_t k    = constant->getValue().zextOrTrunc(64).getZExtValue() & mask;
                auto condition      = ComparedWith(*reading->expr, predicate, k);
                if (condition == nullptr) {
                    continue;
                }
                // The constants the tree is built from and the constant compared
                // with, each with its negation and its complement: where an
                // obfuscated equality turns.
                llvm::SmallVector< uint64_t, 24 > points;
                const auto offer = [&](uint64_t v) {
                    v &= mask;
                    if (points.size() < 24 && !llvm::is_contained(points, v)) {
                        points.push_back(v);
                    }
                };
                // Two trees compared are read as their exclusive or: what meets is its
                // operands.
                const Expr *left  = reading->expr.get();
                const Expr *right = nullptr;
                if (difference != nullptr && left->kind == Expr::Kind::kXor && left->children.size() == 2) {
                    right = left->children[1].get();
                    left  = left->children[0].get();
                }
                if (difference == nullptr || right != nullptr) {
                    if (const auto zero = AffineZero(*left, right, k, bw)) {
                        offer(*zero);
                    }
                }
                offer(k);
                offer(~k + 1);
                offer(~k);
                for (const auto *ti : reading->tree) {
                    for (const auto &operand : ti->operands()) {
                        if (const auto *c = llvm::dyn_cast< llvm::ConstantInt >(operand.get());
                            c != nullptr && c->getBitWidth() <= 64)
                        {
                            const uint64_t v = static_cast< uint64_t >(c->getValue().getSExtValue());
                            offer(v);
                            offer(~v + 1);
                            offer(~v);
                        }
                    }
                }
                const auto passes_equality_probes = [mask, bw](const Expr &cond, uint64_t pt, bool unequal) {
                    std::vector< uint64_t > arg(1, pt & mask);
                    const uint64_t at_pt = EvalExpr(cond, arg, bw) & 1;
                    if (at_pt != (unequal ? 0ULL : 1ULL)) {
                        return false;
                    }
                    const uint64_t probes[] = {
                        (pt ^ 1ULL) & mask,
                        (pt + 1ULL) & mask,
                        (pt - 1ULL) & mask,
                        0ULL,
                        mask,
                        0x5555555555555555ULL & mask,
                    };
                    for (const uint64_t x : probes) {
                        if (x == (pt & mask)) {
                            continue;
                        }
                        arg[0] = x;
                        if ((EvalExpr(cond, arg, bw) & 1) != (unequal ? 1ULL : 0ULL)) {
                            return false;
                        }
                    }
                    return true;
                };
                const uint32_t leaf_width = leaf->getType()->getIntegerBitWidth();
                bool rewritten            = false;
                // Over the products of the value first (`OverProducts`): a hash
                // `m = x * P` tested through `x * -P` turns at `x == v * P^-1`
                // for a `v` the tree over `m` holds, which no constant of the tree
                // over `x` is, and the question over `m` holds no product. The
                // comparison is then written over `m` where the tree computes it.
                if (const auto products = options.constant_product_reading == ConstantProductReading::kLinear
                        ? std::vector< ProductVariable >{}
                        : ProductVariables(*condition, 1);
                    !products.empty() && leaf_width == bw && bw <= 64)
                {
                    const uint64_t factor  = products.front().factor;
                    const uint64_t inverse = OddInverse(factor, bw);
                    const auto over        = OverProducts(*condition, products, bw);
                    llvm::SmallVector< uint64_t, 24 > over_points;
                    const auto offer_over = [&](uint64_t v) {
                        v &= mask;
                        if (over_points.size() < 24 && !llvm::is_contained(over_points, v)) {
                            over_points.push_back(v);
                        }
                    };
                    offer_over(k);
                    offer_over(~k + 1);
                    offer_over(~k);
                    llvm::SmallVector< const Expr *, 32 > nodes{ over.get() };
                    while (!nodes.empty()) {
                        const Expr *node = nodes.pop_back_val();
                        if (node->kind == Expr::Kind::kConstant) {
                            offer_over(node->constant_val);
                            offer_over(~node->constant_val + 1);
                            offer_over(~node->constant_val);
                        }
                        for (const auto &child : node->children) {
                            nodes.push_back(child.get());
                        }
                    }
                    // The product the tree already computes, when it does: its
                    // poison is the comparison's, once its own flags are gone. A tree
                    // that is the product and nothing else is the comparison as it was,
                    // and is written over the value instead.
                    llvm::Instruction *product = nullptr;
                    for (auto *ti : reading->tree) {
                        auto *mul = llvm::dyn_cast< llvm::BinaryOperator >(ti);
                        if (mul == nullptr || mul->getOpcode() != llvm::Instruction::Mul || reading->tree.size() < 2
                            || !dominators.dominates(mul, cmp))
                        {
                            continue;
                        }
                        for (unsigned side = 0; side < 2; ++side) {
                            const auto *c = llvm::dyn_cast< llvm::ConstantInt >(mul->getOperand(1 - side));
                            if (mul->getOperand(side) == leaf && c != nullptr
                                && (c->getValue().zextOrTrunc(64).getZExtValue() & mask) == factor)
                            {
                                product = mul;
                            }
                        }
                    }
                    for (const uint64_t point : over_points) {
                        for (const bool unequal : { false, true }) {
                            if (!passes_equality_probes(*over, point, unequal)) {
                                continue;
                            }
                            auto test = Expr::CmpEq(Expr::Variable(0), Expr::Constant(point));
                            if (unequal) {
                                test = Expr::BitwiseXor(std::move(test), Expr::Constant(1));
                            }
                            const auto proof =
                                VerifyExprsWithStrategy(*over, *test, reading->var_names, bw, options.z3_settings);
                            if (!proof.equivalent || proof.unknown) {
                                continue;
                            }
                            llvm::IRBuilder<> builder(cmp);
                            llvm::Value *tested_value = leaf;
                            uint64_t at               = (point * inverse) & mask;
                            if (product != nullptr) {
                                product->dropPoisonGeneratingFlags();
                                tested_value = product;
                                at           = point;
                            }
                            auto *replacement = builder.CreateICmp(
                                unequal ? llvm::CmpInst::ICMP_NE : llvm::CmpInst::ICMP_EQ, tested_value,
                                llvm::ConstantInt::get(leaf->getType(), at), "cobra.equality"
                            );
                            if (DetectDebug()) {
                                llvm::errs() << "cobra: equality over a product " << *cmp << " -> " << *replacement
                                             << "\n";
                            }
                            cmp->replaceAllUsesWith(replacement);
                            replacement->takeName(cmp);
                            llvm::RecursivelyDeleteTriviallyDeadInstructions(cmp);
                            rewritten = changed = true;
                            break;
                        }
                        if (rewritten) {
                            break;
                        }
                    }
                }
                for (const uint64_t point : points) {
                    if (rewritten) {
                        break;
                    }
                    if (leaf_width < 64 && (point >> leaf_width) != 0) {
                        continue;
                    }
                    for (const bool unequal : { false, true }) {
                        if (!passes_equality_probes(*condition, point, unequal)) {
                            continue;
                        }
                        auto test = Expr::CmpEq(Expr::Variable(0), Expr::Constant(point));
                        if (unequal) {
                            test = Expr::BitwiseXor(std::move(test), Expr::Constant(1));
                        }
                        const auto proof =
                            VerifyExprsWithStrategy(*condition, *test, reading->var_names, bw, options.z3_settings);
                        if (!proof.equivalent || proof.unknown) {
                            continue;
                        }
                        llvm::IRBuilder<> builder(cmp);
                        auto *replacement = builder.CreateICmp(
                            unequal ? llvm::CmpInst::ICMP_NE : llvm::CmpInst::ICMP_EQ, leaf,
                            llvm::ConstantInt::get(leaf->getType(), point), "cobra.equality"
                        );
                        cmp->replaceAllUsesWith(replacement);
                        replacement->takeName(cmp);
                        llvm::RecursivelyDeleteTriviallyDeadInstructions(cmp);
                        rewritten = changed = true;
                        break;
                    }
                    if (rewritten) {
                        break;
                    }
                }
                // A condition true on more than one value may still be one test of some of
                // its bits: `x & m == k`.
                if (!rewritten && leaf_width == bw && bw <= 64) {
                    // Worth it only when more of the tree goes with the comparison than the
                    // `and` it adds: a tree something else still reads stays, and a mask in
                    // place of what InstCombine would fold anyway is one instruction more.
                    llvm::SmallPtrSet< llvm::Instruction *, 16 > dying(reading->tree.begin(), reading->tree.end());
                    dying.erase(difference);
                    dying.erase(yielded);
                    for (bool shrunk = true; shrunk;) {
                        shrunk = false;
                        for (auto *inst : llvm::make_early_inc_range(dying)) {
                            const bool kept = llvm::any_of(inst->users(), [&](const llvm::User *user) {
                                const auto *reader = llvm::dyn_cast< llvm::Instruction >(user);
                                return reader != cmp && reader != difference && reader != yielded
                                    && (reader == nullptr || !dying.contains(reader));
                            });
                            if (kept) {
                                dying.erase(inst);
                                shrunk = true;
                            }
                        }
                    }
                    // With `unblock_shared_values`, against the tree as the comparison
                    // reads it, what other readers keep counted as if it read it alone.
                    size_t at_stake = dying.size();
                    if (options.unblock_shared_values) {
                        at_stake = static_cast< size_t >(llvm::count_if(reading->tree, [&](const llvm::Instruction *ti) {
                            return ti != difference && ti != yielded;
                        }));
                    }
                    const auto masked = ReadMaskedEquality(*condition, points, bw, random);
                    if (masked.has_value() && masked->mask != 0
                        && at_stake > (masked->mask == mask ? 0U : 1U))
                    {
                        auto test = Expr::CmpEq(
                            masked->mask == mask ? Expr::Variable(0)
                                                 : Expr::BitwiseAnd(Expr::Variable(0), Expr::Constant(masked->mask)),
                            Expr::Constant(masked->value)
                        );
                        if (!masked->equal) {
                            test = Expr::BitwiseXor(std::move(test), Expr::Constant(1));
                        }
                        const auto proof =
                            VerifyExprsWithStrategy(*condition, *test, reading->var_names, bw, options.z3_settings);
                        if (proof.equivalent && !proof.unknown) {
                            llvm::IRBuilder<> builder(cmp);
                            llvm::Value *bits = leaf;
                            if (masked->mask != mask) {
                                bits = builder.CreateAnd(
                                    leaf, llvm::ConstantInt::get(leaf->getType(), masked->mask), "cobra.bits"
                                );
                            }
                            auto *replacement = builder.CreateICmp(
                                masked->equal ? llvm::CmpInst::ICMP_EQ : llvm::CmpInst::ICMP_NE, bits,
                                llvm::ConstantInt::get(leaf->getType(), masked->value), "cobra.equality"
                            );
                            if (DetectDebug()) {
                                llvm::errs() << "cobra: masked equality " << *cmp << " -> " << *replacement << "\n";
                            }
                            cmp->replaceAllUsesWith(replacement);
                            replacement->takeName(cmp);
                            llvm::RecursivelyDeleteTriviallyDeadInstructions(cmp);
                            changed = true;
                        }
                    }
                }
            }
            return changed;
        }

        // The fingerprint of the arms a `select` was last compared over
        // (`ReadSelectsUnderTheirDemandedBits`), kept on the `select`.
        constexpr const char *kArmsReadMD = "cobra.arms";

        // The instructions of `cand`'s tree from `start` down, and the leaves
        // they reach. A `select`'s arms are followed only `through_selects`:
        // otherwise only its condition, whose poison is the `select`'s whatever
        // it chooses. A `freeze` or a phi ends the walk.
        void ConeOf(
            const MBACandidate &cand, llvm::Value *start, bool through_selects,
            llvm::SmallPtrSetImpl< llvm::Instruction * > &instructions, llvm::SmallPtrSetImpl< llvm::Value * > &leaves
        ) {
            const llvm::DenseSet< const llvm::Value * > tree(cand.tree.begin(), cand.tree.end());
            const llvm::DenseSet< const llvm::Value * > leaf_set(cand.leaf_values.begin(), cand.leaf_values.end());
            llvm::SmallPtrSet< llvm::Value *, 32 > seen;
            llvm::SmallVector< llvm::Value *, 32 > pending{ start };
            while (!pending.empty()) {
                llvm::Value *value = pending.pop_back_val();
                if (!seen.insert(value).second) {
                    continue;
                }
                if (leaf_set.contains(value)) {
                    leaves.insert(value);
                    continue;
                }
                auto *inst = llvm::dyn_cast< llvm::Instruction >(value);
                if (inst == nullptr || !tree.contains(inst)) {
                    continue;
                }
                instructions.insert(inst);
                if (llvm::isa< llvm::FreezeInst >(inst) || llvm::isa< llvm::PHINode >(inst)) {
                    continue;
                }
                if (auto *inner = llvm::dyn_cast< llvm::SelectInst >(inst); inner != nullptr && !through_selects) {
                    pending.push_back(inner->getCondition());
                    continue;
                }
                for (llvm::Value *operand : inst->operands()) {
                    pending.push_back(operand);
                }
            }
        }

        // Whether an instruction of an arm computes nothing undefined once its
        // flags are gone: no division, no shift by an amount that may reach the
        // width, no call. What is left of its poison is its operands'.
        bool PoisonOnlyFromOperands(const llvm::Instruction &inst) {
            if (llvm::isa< llvm::CastInst >(inst) || llvm::isa< llvm::CmpInst >(inst)
                || llvm::isa< llvm::SelectInst >(inst) || llvm::isa< llvm::FreezeInst >(inst))
            {
                return true;
            }
            const auto *binary = llvm::dyn_cast< llvm::BinaryOperator >(&inst);
            if (binary == nullptr || binary->isIntDivRem()) {
                return false;
            }
            if (binary->isShift()) {
                const auto *amount = llvm::dyn_cast< llvm::ConstantInt >(binary->getOperand(1));
                return amount != nullptr && amount->getValue().ult(binary->getType()->getScalarSizeInBits());
            }
            return true;
        }

        // A `select` whose readers look at some of its bits only, when its arms
        // agree on those bits, is either arm: `c ? a : b` and `b` then differ
        // nowhere a reader looks. A 32-bit step held in 64 bits and masked after
        // it reads this way when one arm is a rewrite of the other that agrees
        // with it in the low half only - its condition then decides nothing.
        //
        // The bits are LLVM's `DemandedBits`, and the agreement is a proof that
        // `(a ^ b) & demanded` is zero over every value of the leaves, asked of
        // the tree over both arms, then of its shared cuts (where a value both
        // arms read is one variable, which the change of variable needs), each
        // with the products taken out when the solver has no answer. A random
        // evaluation refutes most `select`s before any question is asked.
        //
        // The arm kept is read where the condition chose the other. So its
        // leaves must never be `undef` (an arm reads its own copy of one), its
        // instructions lose the flags that make them poison, and none of them
        // may compute anything undefined of their own (`PoisonOnlyFromOperands`);
        // each leaf it reads must be poison-free or poison the other arm
        // whatever that arm chooses, so the arm kept is poison only where the
        // `select` was.
        bool ReadSelectsUnderTheirDemandedBits(
            llvm::Function &f, llvm::DominatorTree &dominators, const CobraPassOptions &options,
            uint64_t options_tag, DemandedBitsOracle &demanded_oracle, uint64_t &reader_flags_dropped
        ) {
            if (!options.z3_verify) {
                return false;
            }
            llvm::SmallVector< llvm::WeakVH, 32 > selects;
            for (auto &inst : llvm::instructions(f)) {
                if (auto *select = llvm::dyn_cast< llvm::SelectInst >(&inst); select != nullptr
                    && (options.active_blocks == nullptr
                        || options.active_blocks->contains(select->getParent()))
                    && select->getType()->isIntegerTy() && select->getType()->getIntegerBitWidth() <= 64
                    && select->getType()->getIntegerBitWidth() > 1 && select->getTrueValue() != select->getFalseValue()
                    && llvm::isa< llvm::Instruction >(select->getTrueValue())
                    && llvm::isa< llvm::Instruction >(select->getFalseValue()))
                {
                    selects.emplace_back(select);
                }
            }
            if (selects.empty()) {
                return false;
            }
            const uint64_t tag = options_tag ^ 0x41524D5352454144ULL;
            llvm::AssumptionCache assumptions(f);
            std::optional< llvm::DemandedBits > demanded;
            llvm::SmallPtrSet< const llvm::Value *, 32 > never_undef;
            std::mt19937_64 random(0x434F4252414D53ULL);
            bool changed = false;
            for (const llvm::WeakVH &handle : selects) {
                auto *select = llvm::dyn_cast_or_null< llvm::SelectInst >(handle);
                if (select == nullptr || select->use_empty() || !dominators.isReachableFromEntry(select->getParent())) {
                    continue;
                }
                if (!demanded.has_value()) {
                    demanded.emplace(f, assumptions, dominators);
                }
                const uint32_t bw   = select->getType()->getIntegerBitWidth();
                const uint64_t mask = Bitmask(bw);
                uint64_t bits       = demanded->getDemandedBits(select).getZExtValue() & mask;
                // With `unblock_shared_values`, a `select` some readers read whole
                // is read again for the others: under the bits they demand, and
                // replaced in their uses alone.
                llvm::SmallVector< llvm::Use *, 8 > partial;
                if (bits == mask && options.unblock_shared_values) {
                    uint64_t narrow = 0;
                    for (llvm::Use &use : select->uses()) {
                        const auto *user = llvm::dyn_cast< llvm::Instruction >(use.getUser());
                        if (user == nullptr || !user->getType()->isIntegerTy()
                            || user->getType()->getIntegerBitWidth() > 64)
                        {
                            continue;
                        }
                        const uint64_t read = demanded->getDemandedBits(&use).getZExtValue() & mask;
                        if (read != mask && read != 0) {
                            narrow |= read;
                            partial.push_back(&use);
                        }
                    }
                    if (!partial.empty() && narrow != mask) {
                        bits = narrow;
                    } else {
                        partial.clear();
                    }
                }
                if (bits == mask || bits == 0) {
                    continue;
                }
                auto *on_true  = select->getTrueValue();
                auto *on_false = select->getFalseValue();
                llvm::Instruction *both = llvm::BinaryOperator::CreateXor(on_true, on_false, "cobra.arms", select);
                auto candidates         = ExpandMbaCandidate(
                    { both }, 1, options.max_vars, tag, options.cost_model, options.max_tree_nodes, {}
                );
                const MBACandidate *full = nullptr;
                for (const auto &candidate : candidates) {
                    if (candidate.root == both && candidate.node_limit == 0 && candidate.expr != nullptr) {
                        full = &candidate;
                        break;
                    }
                }
                const auto discard = [&] {
                    both->eraseFromParent();
                    both = nullptr;
                };
                if (full == nullptr) {
                    discard();
                    continue;
                }
                // Asked once per tree and demanded bits.
                const uint64_t key = EqualityReadKey(full->fingerprint, tag ^ bits);
                if (auto *node = select->getMetadata(kArmsReadMD); node != nullptr && node->getNumOperands() == 1) {
                    if (auto *seen = llvm::mdconst::dyn_extract< llvm::ConstantInt >(node->getOperand(0));
                        seen != nullptr && seen->getZExtValue() == key)
                    {
                        discard();
                        continue;
                    }
                }
                select->setMetadata(
                    kArmsReadMD,
                    llvm::MDNode::get(
                        select->getContext(),
                        { llvm::ConstantAsMetadata::get(
                            llvm::ConstantInt::get(llvm::Type::getInt64Ty(select->getContext()), key)
                        ) }
                    )
                );
                // What both arms read, held whole where neither arm reads past
                // it on its own: the arms agree as functions of it, and a value
                // both multiply is one variable the change of variable can take.
                llvm::SmallPtrSet< llvm::Instruction *, 32 > true_insts;
                llvm::SmallPtrSet< llvm::Instruction *, 32 > false_insts;
                llvm::SmallPtrSet< llvm::Value *, 16 > unused_leaves;
                ConeOf(*full, on_true, /*through_selects=*/true, true_insts, unused_leaves);
                ConeOf(*full, on_false, /*through_selects=*/true, false_insts, unused_leaves);
                llvm::SmallVector< const llvm::Value *, 8 > common;
                for (llvm::Instruction *inst : true_insts) {
                    if (!false_insts.contains(inst)) {
                        continue;
                    }
                    const bool outermost = llvm::none_of(inst->users(), [&](const llvm::User *user) {
                        const auto *reader = llvm::dyn_cast< llvm::Instruction >(user);
                        return reader != nullptr && true_insts.contains(reader) && false_insts.contains(reader);
                    });
                    if (outermost) {
                        common.push_back(inst);
                    }
                }
                std::vector< MBACandidate > common_cut;
                if (!common.empty()) {
                    common_cut = CutMbaCandidate(
                        both, common, 1, options.max_vars, tag, options.cost_model, options.max_tree_nodes
                    );
                }
                std::vector< MBACandidate > cuts = SharedCutMbaCandidate(
                    *full, 1, options.max_vars, options.max_shared_cuts, tag, options.cost_model,
                    options.max_tree_nodes, {}
                );
                llvm::SmallVector< const MBACandidate *, 8 > readings{ full };
                for (const auto *source : { &common_cut, &cuts }) {
                    for (const auto &cut : *source) {
                        if (cut.root == both && cut.expr != nullptr) {
                            readings.push_back(&cut);
                        }
                    }
                }
                const MBACandidate *proved = nullptr;
                for (const MBACandidate *reading : readings) {
                    if (!llvm::all_of(reading->leaf_values, [&](const llvm::Value *leaf) {
                            return NeverUndef(leaf, never_undef);
                        }))
                    {
                        continue;
                    }
                    bool refuted = false;
                    std::vector< uint64_t > values(reading->var_names.size());
                    for (int probe = 0; probe < 32 && !refuted; ++probe) {
                        for (auto &value : values) {
                            value = random() & mask;
                        }
                        refuted = (EvalExpr(*reading->expr, values, bw) & bits) != 0;
                    }
                    if (refuted) {
                        // Every cut reads more values as free than the whole tree:
                        // what the tree over the true leaves refutes, they do too.
                        if (reading == full) {
                            break;
                        }
                        continue;
                    }
                    const auto masked = Expr::BitwiseAnd(CloneExpr(*reading->expr), Expr::Constant(bits));
                    if (ProvedEqual(*masked, *Expr::Constant(0), reading->var_names, bw, options)) {
                        proved = reading;
                        break;
                    }
                }
                if (proved == nullptr) {
                    discard();
                    continue;
                }
                // Which arm to keep: the one whose companion takes more with it.
                discard();
                const auto dying = [&](llvm::Value *arm) {
                    llvm::SmallPtrSet< llvm::Instruction *, 16 > dead{ select };
                    CollectDead(arm, dead);
                    return dead.size();
                };
                const bool keep_true = dying(on_false) > dying(on_true);
                llvm::Value *keep    = keep_true ? on_true : on_false;
                llvm::Value *other   = keep_true ? on_false : on_true;
                llvm::SmallPtrSet< llvm::Instruction *, 32 > keep_insts;
                llvm::SmallPtrSet< llvm::Value *, 16 > keep_leaves;
                ConeOf(*proved, keep, /*through_selects=*/true, keep_insts, keep_leaves);
                llvm::SmallPtrSet< llvm::Instruction *, 32 > other_insts;
                llvm::SmallPtrSet< llvm::Value *, 16 > other_leaves;
                ConeOf(*proved, other, /*through_selects=*/false, other_insts, other_leaves);
                const bool defined_ops = llvm::all_of(keep_insts, [](const llvm::Instruction *inst) {
                    return PoisonOnlyFromOperands(*inst);
                });
                const bool covered = llvm::all_of(keep_leaves, [&](llvm::Value *leaf) {
                    return other_leaves.contains(leaf) || llvm::isGuaranteedNotToBePoison(leaf);
                });
                if (!defined_ops || !covered) {
                    continue;
                }
                for (llvm::Instruction *inst : keep_insts) {
                    inst->dropPoisonGeneratingFlags();
                    inst->dropPoisonGeneratingMetadata();
                }
                if (DetectDebug()) {
                    llvm::errs() << "cobra: arms agree on the bits read " << *select << " (demanded 0x"
                                 << llvm::utohexstr(bits) << ", kept the " << (keep_true ? "true" : "false")
                                 << " arm)\n";
                }
                llvm::SmallVector< llvm::Instruction *, 8 > select_readers;
                if (partial.empty()) {
                    for (llvm::User *user : select->users()) {
                        if (auto *reader = llvm::dyn_cast< llvm::Instruction >(user)) {
                            select_readers.push_back(reader);
                        }
                    }
                    select->replaceAllUsesWith(keep);
                    select->eraseFromParent();
                } else {
                    for (llvm::Use *use : partial) {
                        if (auto *reader = llvm::dyn_cast< llvm::Instruction >(use->getUser())) {
                            select_readers.push_back(reader);
                        }
                        use->set(keep);
                    }
                }
                demanded_oracle.Invalidate();
                if (!select_readers.empty()) {
                    reader_flags_dropped += DropAssumptionsOfReaders(select_readers, demanded_oracle);
                }
                llvm::RecursivelyDeleteTriviallyDeadInstructions(other, nullptr, nullptr, [&](llvm::Value *gone) {
                    never_undef.erase(gone);
                });
                demanded.reset();
                changed = true;
            }
            return changed;
        }
#endif

    } // namespace

    llvm::PreservedAnalyses
    CobraPass::run(llvm::Function &f, llvm::FunctionAnalysisManager &AM) {
        if (options_.active_blocks != nullptr && options_.active_blocks->empty()) {
            return llvm::PreservedAnalyses::all();
        }
        bool changed = false;

        // What this run contributes to the report. It is accumulated locally
        // and merged once at the end, so nothing in the loop below touches
        // shared state.
        CobraStatistics stats;
        stats.runs           = 1;
        const bool classify  = StatisticsEnabled();
        const auto run_begin = std::chrono::steady_clock::now();
        const auto since     = [](std::chrono::steady_clock::time_point begin) {
            return static_cast< uint64_t >(
                std::chrono::duration_cast< std::chrono::nanoseconds >(
                    std::chrono::steady_clock::now() - begin
                )
                    .count()
            );
        };

        const uint64_t options_tag = OptionsTag(options_);
        const NarrowRootsReadWide narrow_roots(options_.read_narrow_roots_wide);
        const SharedCutOfWideRoots shared_cut_of_wide_roots(options_.shared_cut_wide_roots);
        const DominatingCutOfWideRoots dominating_cut_of_wide_roots(options_.dominating_cut_wide_roots);
        const SharedValuesRead shared_values(options_.unblock_shared_values);
        const BitIntrinsicsRead bit_intrinsics(options_.read_bit_intrinsics);

        // Before anything reads the function: the rewrite changes no block.
        auto &fn_dominators = AM.getResult< llvm::DominatorTreeAnalysis >(f);
        const bool armed   = ReadArmsUnderTheirCondition(f, options_.unblock_shared_values);
        const bool widened = WidenExtendedBitwise(f, fn_dominators, options_.unblock_shared_values);
        const bool hoisted = options_.constant_product_reading != ConstantProductReading::kLinear
            && HoistConstantFactors(f, fn_dominators, options_.unblock_shared_values);
        const bool narrowed = NarrowWideProducts(f, options_.narrow_wide_products);
        if (armed || widened || hoisted || narrowed) {
            changed = true;
            llvm::PreservedAnalyses kept;
            kept.preserveSet< llvm::CFGAnalyses >();
            AM.invalidate(f, kept);
        }
        // `kSharedLeaf`: the products of a value by related constants written over
        // one product, which every collection of this run reads as a leaf, and
        // put back however the run ends (`SharedConstantProducts::Restore`). The
        // run reports a change only for what it rewrote; the analyses are
        // invalidated here and again at the end, since the products were swapped
        // for others of the same value.
        DemandedBitsOracle demanded_bits(f, stats, AM, options_.check_demanded_bits);
        std::optional< SharedConstantProducts > shared_products;
        if (options_.constant_product_reading == ConstantProductReading::kSharedLeaf) {
            shared_products.emplace(f, fn_dominators, demanded_bits);
            if (!shared_products->Any()) {
                shared_products.reset();
            }
        }
        const auto invalidate_instructions = [&] {
            llvm::PreservedAnalyses kept;
            kept.preserveSet< llvm::CFGAnalyses >();
            AM.invalidate(f, kept);
        };
        if (shared_products) {
            changed = changed || shared_products->Merged();
            invalidate_instructions();
            demanded_bits.Invalidate();
        }
        const HeldConstantProducts held_products(shared_products ? shared_products->Kind() : 0);
        const auto restore_products = llvm::make_scope_exit([&] {
            if (shared_products) {
                shared_products->Restore(f, changed);
                invalidate_instructions();
            }
        });

        const DemandedMaskFn demanded = [&](llvm::Instruction *inst) {
            return demanded_bits.MaskOf(inst);
        };

        const auto detect_begin = std::chrono::steady_clock::now();
        auto candidates = DetectMbaCandidates(
            f, options_.min_ast_size, options_.max_vars, options_tag, options_.cost_model,
            options_.max_tree_nodes, demanded, options_.read_conditions,
            options_.cut_wide_roots ? options_.max_recut_nodes : 0, options_.active_blocks
        );
        stats.detect_nanoseconds += since(detect_begin);
        stats.detected = candidates.size();

        const auto is_tier_a_consumers = [](uint32_t mask) {
            constexpr uint32_t kTierAMask = ConsumerBit(CandidateConsumer::kPointerOffset)
                | ConsumerBit(CandidateConsumer::kCompared)
                | ConsumerBit(CandidateConsumer::kCallArgument)
                | ConsumerBit(CandidateConsumer::kReturned);
            return (mask & kTierAMask) != 0;
        };
        if (options_.prioritize_tier_a_recuts && candidates.size() > 1) {
            std::stable_partition(candidates.begin(), candidates.end(), [&](const MBACandidate &c) {
                return c.root != nullptr && is_tier_a_consumers(ConsumerMask(c.root));
            });
        }

        // What each queued candidate is, parallel to `candidates`: only these
        // first ones are expressions the function holds.
        std::vector< CandidateOrigin > origins(candidates.size(), CandidateOrigin::kDetected);

        // `CobraPassOptions::retry_undecided_roots`: the fingerprints of turned-down
        // roots, held until their ladders decide.
        DeferredFingerprints deferred;

        NumCandidates += candidates.size();

        auto &cache = SharedOutcomeCache();

        // The oracle's dominator tree: built once per run (the pass never changes CFG).
        const llvm::DominatorTree *dominators = &demanded_bits.Dominators();
        const auto declined_loop_carried_candidate = [&](const MBACandidate &c) -> bool {
            if (!options_.skip_loop_carried_phis || c.root == nullptr || c.tree_size <= 16) {
                return false;
            }
            if (!TouchesLoopCarriedPhi(c, *dominators)) {
                return false;
            }
            const uint32_t mask = ConsumerMask(c.root);
            return (mask & (ConsumerBit(CandidateConsumer::kPointerOffset)
                            | ConsumerBit(CandidateConsumer::kCompared))) == 0;
        };

        const auto pass_deadline = options_.max_pass_ms > 0
            ? std::chrono::steady_clock::now() + std::chrono::milliseconds(options_.max_pass_ms)
            : std::chrono::steady_clock::time_point::max();

        // Every queued candidate's key, parallel to `candidates`, and the
        // candidates handed to the workers as they are queued (`Speculation`).
        auto &speculation    = Speculation::Instance();
        const uint64_t run_id = speculation.Enabled() ? speculation.BeginRun() : 0;
        std::vector< std::string > keys;
        llvm::DenseMap< const llvm::Instruction *, llvm::SmallVector< std::string, 8 > > seen_root_keys;
        const auto queue_key = [&](const MBACandidate &queued) {
            keys.push_back(CandidateKey(queued, options_));
            if (queued.root != nullptr) {
                auto &root_keys = seen_root_keys[queued.root];
                if (!llvm::is_contained(root_keys, keys.back())) {
                    root_keys.push_back(keys.back());
                }
            }
            const bool past_pass_deadline =
                options_.max_pass_ms > 0 && std::chrono::steady_clock::now() >= pass_deadline;
            const bool tier_b_non_full = options_.prioritize_tier_a_recuts && queued.node_limit != 0
                && queued.root != nullptr && !is_tier_a_consumers(ConsumerMask(queued.root));
            if (speculation.Enabled() && !past_pass_deadline && !tier_b_non_full
                && (queued.node_limit == 0 || queued.boundary_cut || IsSharedCutLimit(queued.node_limit)
                    || IsDominatingCutLimit(queued.node_limit))
                && queued.expr != nullptr && queued.root != nullptr && !queued.root->use_empty()
                && !declined_loop_carried_candidate(queued)
                && !cache.Find(keys.back()).has_value())
            {
                const uint32_t budget = Budget(queued, options_);
                if (speculation.Submit(keys.back(), queued, options_, budget, run_id)) {
                    ++stats.background_submitted;
                }
            }
        };
        for (const auto &detected : candidates) {
            queue_key(detected);
        }

        // Rejected candidates put their inner roots back on the queue, so an
        // expression stays reachable even when the tree enclosing it is not
        // something CoBRA can do anything with. Each descent strictly shrinks
        // the tree and `attempted` bars repeats, so the queue always drains.
        //
        // They also put the same root back with the tree cut shorter. Descending
        // reaches expressions the root buries; re-cutting reaches the one the
        // root *is*, written in operands the full expansion dissolved. A tree is
        // therefore attempted once per cut, not once per root.
        //
        // A tree is claimed when it is queued, not when it is reached: the same
        // sub-expression is an inner root of every tree that encloses it, and
        // building the candidate is what costs — a tree walk and a signature
        // sweep — whether or not the queue ever gets to it.
        llvm::DenseSet< std::pair< llvm::Instruction *, uint32_t > > attempted;
        for (const auto &cand : candidates) {
            attempted.insert({ cand.root, cand.node_limit });
        }

        // For reading what the function already holds in place of building it
        // (`IrReuse`): the dominator tree, built when the first rewrite needs
        // it - the pass never touches the control flow - and the instructions
        // earlier rewrites of this run left without readers, which stay in the
        // function until the run ends.
        llvm::DenseSet< const llvm::Instruction * > retired;
        // Rewrites applied so far in this run, and the roots they replaced.
        uint64_t rewrites_this_run = 0;
        llvm::DenseSet< const llvm::Value * > replaced_roots;

        // Multi-root `kDyingInstructions` deadlock breaker: when two or more
        // roots share an obfuscated MBA sub-DAG, rewriting any single root
        // appears over-budget because the shared sub-DAG remains live for its
        // sibling(s). Defer such candidates and approve a connected cluster
        // only when committing the cluster strictly reduces total IR count
        // (`joint_added < joint_dying.size()`).
        struct DeferredSharedCandidate
        {
            size_t index            = 0;
            llvm::Instruction *root = nullptr;
            uint32_t node_limit     = 0;
            size_t added_insns      = 0;
            llvm::SmallPtrSet< const llvm::Instruction *, 32 > tree_set;
            bool re_enqueued        = false;
        };
        std::vector< DeferredSharedCandidate > deferred_shared;
        llvm::SmallDenseSet< std::pair< const llvm::Instruction *, uint32_t >, 16 >
            deadlock_approved_roots;
        // Full-root rewrites that emit multiple instructions over a tree with
        // shared internal values defer once to test whether a shared-value cut
        // achieves strictly higher net instruction savings (e.g. reusing an
        // existing shared operand in 0 instructions instead of rebuilding it).
        llvm::SmallPtrSet< const llvm::Instruction *, 16 > shared_cut_checked;
        llvm::DenseMap< const llvm::Instruction *, int64_t > shared_cut_min_savings;

        // `propagate_constant_roots`: the replaced values a constant now stands
        // for - roots rewritten to one, and the readers folded after them - and
        // the roots queued again and not yet reached.
        llvm::DenseSet< const llvm::Value * > constant_values;
        llvm::DenseSet< const llvm::Instruction * > requeued_roots;
        // How often each enclosing root was re-collected after an inner root
        // inside its tree simplified to a smaller non-constant expression.
        llvm::DenseMap< const llvm::Instruction *, unsigned > inner_recollected;
        // `unblock_shared_values`: how often each root was read again this run
        // because a value its tree shares was rewritten under it.
        llvm::DenseMap< const llvm::Instruction *, unsigned > shared_rereads;
        // `root` collected afresh from the function as it now stands.
        const auto collect_again = [&](llvm::Instruction *root) -> std::optional< MBACandidate > {
            llvm::Instruction *roots[] = { root };
            auto fresh                 = ExpandMbaCandidate(
                roots, options_.min_ast_size, options_.max_vars, options_tag, options_.cost_model,
                options_.max_tree_nodes, demanded, options_.cut_wide_roots ? options_.max_recut_nodes : 0
            );
            for (auto &collected : fresh) {
                if (collected.root == root) {
                    return std::move(collected);
                }
            }
            return std::nullopt;
        };

        for (size_t index = 0; index < candidates.size(); ++index) {
            auto &cand = candidates[index];

            // Whether this candidate's question is left for a later run: its proof
            // ran out of time, its rewrite did not fit, or its tree went stale. A
            // root whose ladder holds such a rung keeps no fingerprint under
            // `retry_undecided_roots`, so the next run collects it again.
            bool left_for_later = false;
            // Set when the candidate is taken again at once (`VerifyCandidateOrOrdinary`):
            // the pass that builds the rewrite finishes it.
            bool taken_again = false;
            const auto finished = llvm::make_scope_exit([&] {
                if (!options_.retry_undecided_roots || taken_again) {
                    return;
                }
                if (const auto head = deferred.Finish(index, left_for_later)) {
                    const auto &owner = candidates[*head];
                    if (!replaced_roots.contains(owner.root)) {
                        RecordMbaFingerprint(owner.root, owner.fingerprint, options_tag);
                    }
                }
            });

            // A root an earlier rewrite replaced has no readers left. Its
            // re-cuts and inner roots were queued before that happened, and
            // solving them now buys nothing.
            // Every way of passing a queued candidate by without solving it
            // also takes back what was handed to the workers for it.
            const auto pass_by = [&] {
                if (speculation.Enabled()) {
                    speculation.Withdraw(keys[index], stats);
                }
            };

            if (options_.max_pass_ms > 0 && std::chrono::steady_clock::now() >= pass_deadline) {
                left_for_later = true;
                pass_by();
                continue;
            }

            if (origins[index] == CandidateOrigin::kRecollected) {
                requeued_roots.erase(cand.root);
            }

            if (cand.root->use_empty()) {
                ++stats.dead_roots;
                pass_by();
                continue;
            }

            // An unreachable root is no value at all, and reading what dominates
            // it is meaningless there: every definition dominates an
            // unreachable use, so a rewrite could read the root's own readers
            // and close a cycle through it.
            if (!dominators->isReachableFromEntry(cand.root->getParent())) {
                ++stats.unreachable_roots;
                pass_by();
                continue;
            }

            // A tree collected before a root inside it was replaced describes
            // values the root no longer reads: the replaced root stays in the
            // function until the run ends, unread, still computing the old tree
            // with its old flags and its own reading of what may be poison. As
            // a leaf it would be read back by the rewrite; inside the tree it
            // is a shape the next run will not see. Either way the tree is left
            // for the next run, which collects it from the simplified function.
            //
            // Measured both ways over one whole workload, with identical
            // labels: skipping only trees that *read* a replaced root as a leaf
            // cost 98.5 s and emitted 2814 instructions; skipping every tree
            // that holds one cost 45.5 s and emitted 2756 - the trees built on
            // a replaced root were mostly the ones the solver ran out of time on.
            //
            // The summands a sum-group candidate adds back (`sum_residual`) are
            // read the same way, as they were when the candidate was queued, so
            // a replaced one is the same stale reading: added back, it would give
            // a replaced root a reader again - one the deletion of the run's
            // leftovers below does not expect, and would delete from under it.
            //
            // Under `propagate_constant_roots` a tree whose replaced values are
            // all constants now is collected again in place instead: the next
            // run would find the same tree with those constants in it, and the
            // values it reads are the function's own. A root with a fresh
            // collection queued already is answered by that one. And a root
            // queued again for a constant is re-read whatever went stale in it
            // since: it waits at the end of the queue, and the roots inside its
            // tree are often rewritten before it is reached - into smaller
            // forms that are no constants, but that it reads all the same.
            if (!replaced_roots.empty()) {
                bool stale          = false;
                bool only_constants = true;
                const auto note     = [&](const llvm::Value *value) {
                    if (replaced_roots.contains(value)) {
                        stale          = true;
                        only_constants = only_constants && constant_values.contains(value);
                    }
                };
                for (const auto *node : cand.tree) {
                    note(node);
                }
                for (const auto *leaf : cand.leaf_values) {
                    note(leaf);
                }
                for (const auto &summand : cand.sum_residual) {
                    note(summand.first);
                }
                if (stale) {
                    ++stats.stale_trees;
                    const bool recollected = origins[index] == CandidateOrigin::kRecollected;
                    const bool propagated =
                        options_.propagate_constant_roots && (only_constants || recollected);
                    if (propagated && requeued_roots.contains(cand.root)) {
                        pass_by();
                        continue;
                    }
                    // With `unblock_shared_values`, any reading of a root whose tree a
                    // rewrite of a value it shares changed is read again from the
                    // function as it now stands, once or twice a run: the root gets the
                    // simpler form now, not after another run.
                    const bool shared_reread = options_.unblock_shared_values
                        && !replaced_roots.contains(cand.root) && shared_rereads[cand.root] < 2;
                    const bool rereadable = (propagated && cand.sum_residual.empty() && !cand.boundary_cut
                                             && (origins[index] == CandidateOrigin::kDetected
                                                 || origins[index] == CandidateOrigin::kInnerRoot
                                                 || origins[index] == CandidateOrigin::kRecollected))
                        || shared_reread;
                    if (shared_reread) {
                        ++shared_rereads[cand.root];
                    }
                    auto fresh = rereadable ? collect_again(cand.root) : std::nullopt;
                    pass_by();
                    if (!fresh) {
                        left_for_later = true;
                        continue;
                    }
                    if (DetectDebug()) {
                        llvm::errs() << "cobra: re-read over the constants it holds" << *cand.root << "\n";
                    }
                    cand        = std::move(*fresh);
                    keys[index] = CandidateKey(cand, options_);
                    ++stats.constant_trees_reread;
                }
            }

            // The demanded mask was read when the candidate was queued. A
            // rewrite since then can give the root readers it did not have -
            // an earlier rewrite may *be* this root, read back as the cheapest
            // way to build its replacement - and a proof on the old, narrower
            // mask says nothing about the bits those readers look at. So the
            // mask is read again, and a candidate whose readers now look at
            // more than it was collected for is left for the next run, which
            // collects it afresh.
            if (rewrites_this_run != 0 && cand.root->getType()->isIntegerTy()
                && cand.root->getType()->getIntegerBitWidth() <= 64)
            {
                // A reading for some readers answers to what those still demand.
                uint64_t asked = 0;
                if (!cand.reader_uses.empty()) {
                    for (llvm::Use *use : cand.reader_uses) {
                        asked |= use->get() == cand.root ? demanded_bits.MaskOfUse(*use) : 0;
                    }
                }
                const uint32_t demand_width =
                    cand.slice_width != 0 ? cand.slice_width : cand.bitwidth;
                const uint64_t now = CandidateDemand(
                    cand.reader_uses.empty() ? demanded_bits.MaskOf(cand.root) : asked, demand_width,
                    cand.slice_extension, !cand.sum_residual.empty()
                );
                if ((now & ~cand.demanded_mask) != 0) {
                    ++stats.demanded_grew;
                    left_for_later = true;
                    pass_by();
                    continue;
                }
            }

            // Only a full collection speaks for the tree rooted at an
            // instruction; a re-cut saw part of it, so recording its verdict
            // would tell the next run the whole tree was examined.
            bool undecided_refusal = false;
            const auto record_rejection = [&] {
                if (cand.node_limit != 0 || undecided_refusal) {
                    return;
                }
                if (options_.retry_undecided_roots) {
                    deferred.Defer(index);
                } else {
                    RecordMbaFingerprint(cand.root, cand.fingerprint, options_tag);
                }
            };

            // Everything the report wants to know about this candidate is read
            // before the solve: afterwards the root may have been replaced, and
            // what used to read it reads the rewrite instead.
            const unsigned variables = static_cast< unsigned >(
                std::min< size_t >(cand.var_names.size(), CobraStatistics::kMaxVariableRow)
            );
            // Asked unconditionally when policy or net-cost pricing needs it.
            const uint32_t consumers =
                (classify || options_.skip_loop_carried_phis || options_.prioritize_tier_a_recuts
                 || !PricedByTree(cand, options_))
                ? ConsumerMask(cand.root)
                : 0U;
            const auto consumer = PrimaryConsumer(consumers);
            const bool tier_a =
                !options_.prioritize_tier_a_recuts || is_tier_a_consumers(consumers);

            // Re-cuts first: they are the only candidates that read the same
            // operands this one did, so they are worth trying while the IR still
            // looks the way they were collected from.
            //
            // Every list is built before any is queued: pushing can
            // reallocate `candidates`, and `cand` is a reference into it.
            const auto requeue_retries = [&](bool allow_recuts = true) {
                const bool full_root = cand.node_limit == 0;
                const bool tier_b_capped = options_.prioritize_tier_a_recuts && !tier_a;
                if (tier_b_capped && !full_root) {
                    return;
                }
                const bool boolean_groups =
                    !tier_b_capped && IsBooleanCutLimit(cand.node_limit) && options_.affine_reading;
                const bool wide_cut_groups = !tier_b_capped
                    && (IsSharedCutLimit(cand.node_limit) || IsDominatingCutLimit(cand.node_limit))
                    && options_.affine_reading;
                const bool more_shared = !tier_b_capped && IsSharedCutLimit(cand.node_limit);
                const bool more_recut = !tier_b_capped && allow_recuts
                    && cand.node_limit > 0 && cand.node_limit < options_.max_recut_nodes;
                // Only full roots start retry ladders; shared-cut and recut rungs advance
                // strictly along their own ladder without cross-spawning other cut families.
                if (!full_root && !boolean_groups && !wide_cut_groups && !more_shared && !more_recut) {
                    return;
                }
                const auto retry_begin = std::chrono::steady_clock::now();
                const auto slice_begin = std::chrono::steady_clock::now();
                std::vector< MBACandidate > slices;
                const MBACandidate *claimed = &cand;
                std::optional< std::pair< uint32_t, SliceExtension > > read;
                std::vector< MBACandidate > exact;
                if ((full_root || wide_cut_groups) && !tier_b_capped) {
                    read = SliceToRead(cand, options_, stats);
#ifdef COBRA_HAS_Z3
                    if (!read && options_.z3_verify && HoldsComparisonLeaf(cand)) {
                        exact = ExactNarrowReadingMbaCandidate(
                            cand, options_.min_ast_size, options_.max_vars, options_tag,
                            options_.cost_model, options_.max_tree_nodes, demanded
                        );
                    }
#endif
                    for (const auto &reading : exact) {
                        if ((read = SliceToRead(cand, options_, stats, &reading))) {
                            claimed = &reading;
                            break;
                        }
                    }
                    if (read) {
                        slices = SliceMbaCandidate(
                            cand, read->first, read->second, options_.min_ast_size, options_.max_vars,
                            options_tag, options_.cost_model, options_.max_tree_nodes, demanded
                        );
                        if (slices.empty() && claimed != &cand) {
                            slices = SliceMbaCandidate(
                                *claimed, read->first, read->second, options_.min_ast_size,
                                options_.max_vars, options_tag, options_.cost_model,
                                options_.max_tree_nodes, demanded
                            );
                        }
                        if (!slices.empty()) {
                            const auto claim =
                                std::make_shared< const ExtensionClaim >(ExtensionClaim{
                                    .expr = std::shared_ptr< const Expr >(CloneExpr(*claimed->expr)),
                                    .bitwidth  = claimed->bitwidth,
                                    .vars      = static_cast< uint32_t >(claimed->var_names.size()),
                                    .tree_size = static_cast< uint32_t >(claimed->tree_size) });
                            for (auto &slice : slices) {
                                slice.extension_claim = claim;
                            }
                        }
                    }
                }
                stats.slice_nanoseconds += since(slice_begin);

                const auto sum_begin = std::chrono::steady_clock::now();
                std::vector< MBACandidate > groups;
                if (!tier_b_capped && allow_recuts && slices.empty()
                    && (full_root || boolean_groups || wide_cut_groups))
                {
                    ++stats.sum_group_roots;
                    groups = SumGroupSliceMbaCandidates(
                        cand, options_.min_ast_size, options_.max_vars, options_tag,
                        [&](const MBACandidate &group) -> std::optional< std::pair< uint32_t, SliceExtension > > {
                            if (!boolean_groups) {
                                if (auto read = SliceToRead(group, options_, stats)) {
                                    return read;
                                }
                            }
                            if (options_.affine_reading && AffineGroup(group)) {
                                return std::make_pair(group.bitwidth, SliceExtension::kNone);
                            }
                            return std::nullopt;
                        },
                        options_.cost_model, options_.max_tree_nodes, demanded
                    );
                    if (!groups.empty()) {
                        ++stats.sum_group_split;
                        stats.sum_group_groups += groups.size();
                    }
                }
                stats.sum_group_nanoseconds += since(sum_begin);

                std::vector< MBACandidate > boolean;
#ifdef COBRA_HAS_Z3
                const bool can_boolean_cut =
                    full_root || IsDominatingCutLimit(cand.node_limit)
                    || cand.node_limit == kSharedCutLimit;
                if (!tier_b_capped && can_boolean_cut && options_.z3_verify) {
                    const bool reads   = options_.boolean_variables && ReadsConditions(cand);
                    const bool selects = !reads && HoldsComparisonLeaf(cand);
                    if (reads || selects) {
                        boolean = selects
                            ? ExactNarrowReadingMbaCandidate(
                                cand, options_.min_ast_size, options_.max_vars, options_tag,
                                options_.cost_model, options_.max_tree_nodes, demanded
                            )
                            : BooleanCutMbaCandidate(
                                cand, options_.min_ast_size, options_.max_vars, options_tag,
                                options_.cost_model, options_.max_tree_nodes, demanded
                            );
                        for (auto &reading : boolean) {
                            reading.comparison_free_only = selects;
                        }
                    }
                }
#endif

                const auto boundary_begin = std::chrono::steady_clock::now();
                auto boundary = (!tier_b_capped && full_root) ? BoundaryCutMbaCandidate(
                    cand, options_.min_ast_size, options_.max_vars, options_tag,
                    options_.cost_model, options_.max_tree_nodes, demanded
                ) : std::vector< MBACandidate >{};
                stats.boundary_nanoseconds += since(boundary_begin);
                const auto shared_begin = std::chrono::steady_clock::now();
                const uint32_t shared_limit =
                    tier_b_capped ? std::min< uint32_t >(options_.max_shared_cuts, 1U)
                                  : options_.max_shared_cuts;
                auto shared = (full_root || more_shared) ? SharedCutMbaCandidate(
                    cand, options_.min_ast_size, options_.max_vars, shared_limit,
                    options_tag, options_.cost_model, options_.max_tree_nodes, demanded
                ) : std::vector< MBACandidate >{};
                auto dominating = full_root ? DominatingCutMbaCandidate(
                    cand, options_.min_ast_size, options_.max_vars,
                    options_tag, options_.cost_model, options_.max_tree_nodes, demanded
                ) : std::vector< MBACandidate >{};
                if (tier_b_capped && dominating.size() > 1) {
                    dominating.resize(1);
                }
                stats.shared_nanoseconds += since(shared_begin);
                auto extension = (!tier_b_capped && full_root) ? ExtensionCutMbaCandidate(
                    cand, options_.min_ast_size, options_.max_vars, options_tag,
                    options_.cost_model, options_.max_tree_nodes, demanded
                ) : std::vector< MBACandidate >{};
                std::vector< MBACandidate > readers;
                if (!tier_b_capped && full_root && options_.unblock_shared_values && cand.reader_uses.empty()
                    && cand.root->getType()->isIntegerTy() && cand.root->getType()->getIntegerBitWidth() <= 64
                    && !cand.root->hasOneUse())
                {
                    const uint64_t whole = demanded_bits.MaskOf(cand.root);
                    std::vector< std::pair< uint64_t, std::vector< llvm::Use * > > > masks;
                    for (llvm::Use &use : cand.root->uses()) {
                        const uint64_t mask = demanded_bits.MaskOfUse(use) & whole;
                        if (mask == 0 || mask == whole) {
                            continue;
                        }
                        auto found = llvm::find_if(masks, [&](const auto &entry) { return entry.first == mask; });
                        if (found == masks.end()) {
                            masks.push_back({ mask, { &use } });
                        } else {
                            found->second.push_back(&use);
                        }
                    }
                    for (auto &[mask, uses] : masks) {
                        for (llvm::Use &use : cand.root->uses()) {
                            const uint64_t other = demanded_bits.MaskOfUse(use) & whole;
                            if (other != 0 && other != mask && (other & ~mask) == 0
                                && !llvm::is_contained(uses, &use))
                            {
                                uses.push_back(&use);
                            }
                        }
                    }
                    readers = ReaderMbaCandidates(
                        cand, masks, options_.min_ast_size, options_.max_vars, options_tag,
                        options_.cost_model, options_.max_tree_nodes, demanded
                    );
                    if (DetectDebug()) {
                        llvm::errs() << "cobra: readers of" << *cand.root << ": " << masks.size() << " mask(s), "
                                     << readers.size() << " reading(s)\n";
                    }
                }
                auto shifted = (!tier_b_capped && full_root) ? ShiftedLeafCutMbaCandidate(
                    cand, options_.min_ast_size, options_.max_vars, options_tag,
                    options_.cost_model, options_.max_tree_nodes, demanded
                ) : std::vector< MBACandidate >{};
                const auto recut_begin = std::chrono::steady_clock::now();
                const uint32_t recut_limit =
                    tier_b_capped ? std::min< uint32_t >(options_.max_recut_nodes, 6U)
                                  : options_.max_recut_nodes;
                auto recuts = (allow_recuts && (full_root || more_recut))
                    ? RecutMbaCandidate(
                        cand, options_.min_ast_size, options_.max_vars, recut_limit,
                        options_.max_recut_vars, options_tag, options_.cost_model, demanded
                    )
                    : std::vector< MBACandidate >{};
                stats.recut_nanoseconds += since(recut_begin);
                const auto inner_begin = std::chrono::steady_clock::now();

                llvm::SmallVector< llvm::Instruction *, 8 > fresh;
                if (full_root) {
                    for (auto *inner : cand.inner_roots) {
                        if (!attempted.contains({ inner, 0u })) {
                            fresh.push_back(inner);
                        }
                    }
                }
                auto inners = ExpandMbaCandidate(
                    fresh, options_.min_ast_size, options_.max_vars, options_tag,
                    options_.cost_model, options_.max_tree_nodes, demanded,
                    options_.cut_wide_roots ? options_.max_recut_nodes : 0
                );
                stats.inner_nanoseconds += since(inner_begin);
                const auto push_cut = [&](MBACandidate &cut, CandidateOrigin origin, bool defer_parent) {
                    if (!attempted.insert({ cut.root, cut.node_limit }).second) {
                        return;
                    }
                    // Deduplicate identical CandidateKeys on the same root across
                    // non-ladder cut families (BoundaryCut / ExtensionCut / etc.).
                    // Never drop kRecut or kSharedCut rungs here, as doing so
                    // stops their ladder from advancing to subsequent rungs.
                    if (origin != CandidateOrigin::kRecut && origin != CandidateOrigin::kSharedCut
                        && cut.expr != nullptr && cut.root != nullptr)
                    {
                        const std::string cut_key = CandidateKey(cut, options_);
                        auto &root_keys = seen_root_keys[cut.root];
                        if (llvm::is_contained(root_keys, cut_key)) {
                            return;
                        }
                        root_keys.push_back(cut_key);
                    }
                    queue_key(cut);
                    candidates.push_back(std::move(cut));
                    origins.push_back(origin);
                    if (defer_parent && options_.retry_undecided_roots) {
                        deferred.Queue(candidates.size() - 1, index);
                    }
                    ++stats.requeued;
                };
                for (auto &cut : slices) {
                    push_cut(cut, CandidateOrigin::kSlice, true);
                }
                for (auto &cut : groups) {
                    push_cut(cut, CandidateOrigin::kSumGroup, true);
                }
                for (auto &cut : boolean) {
                    push_cut(cut, CandidateOrigin::kBooleanCut, true);
                }
                for (auto &cut : dominating) {
                    push_cut(cut, CandidateOrigin::kSharedCut, true);
                }
                for (auto &cut : shared) {
                    push_cut(cut, CandidateOrigin::kSharedCut, true);
                }
                for (auto &cut : boundary) {
                    push_cut(cut, CandidateOrigin::kBoundaryCut, true);
                }
                for (auto &cut : shifted) {
                    push_cut(cut, CandidateOrigin::kBoundaryCut, true);
                }
                for (auto &cut : readers) {
                    push_cut(cut, CandidateOrigin::kBoundaryCut, true);
                }
                for (auto &cut : extension) {
                    push_cut(cut, CandidateOrigin::kSharedCut, true);
                }
                for (auto &recut : recuts) {
                    push_cut(recut, CandidateOrigin::kRecut, true);
                }
                for (auto &inner : inners) {
                    push_cut(inner, CandidateOrigin::kInnerRoot, false);
                }
                stats.ladder_nanoseconds += since(retry_begin);
            };

            // Whether this candidate stands on a value a loop carries. The dominator tree
            // is built on demand, here as well as for the rewrites, because this question
            // is asked of every candidate.
            const bool loop_phi = TouchesLoopCarriedPhi(cand, *dominators);
            const bool addresses =
                (consumers & ConsumerBit(CandidateConsumer::kPointerOffset)) != 0;
            const bool compares_consumer =
                (consumers & ConsumerBit(CandidateConsumer::kCompared)) != 0;
            const bool allow_loop_recuts =
                !loop_phi || addresses || compares_consumer || cand.tree_size <= 16;

            // What this candidate cost, filled in once the solve is done, and
            // added to every row it belongs to when its fate is known.
            uint64_t spent = 0;
            // Whether every leaf is a constant: then the root is something a plain
            // constant fold reaches and the search was never the thing that would settle
            // it. Read here, before the solve, like everything else the report wants.
            const bool constant_leaves =
                !cand.leaf_values.empty()
                && llvm::all_of(cand.leaf_values, [](const llvm::Value *leaf) {
                       return llvm::isa< llvm::Constant >(leaf);
                   });
            const auto account = [&](bool solved) {
                const unsigned phi_row = loop_phi ? 1 : 0;
                auto &by_phi = stats.by_loop_phi[phi_row];
                ++by_phi.candidates;
                by_phi.solved += solved ? 1 : 0;
                by_phi.nanoseconds += spent;
                if (classify) {
                    auto &crossed = stats.by_loop_phi_consumer[phi_row][static_cast< unsigned >(consumer)];
                    ++crossed.candidates;
                    crossed.solved += solved ? 1 : 0;
                    crossed.nanoseconds += spent;
                }
                if (constant_leaves) {
                    auto &leaves = stats.by_loop_phi_constant_leaves[phi_row];
                    ++leaves.candidates;
                    leaves.solved += solved ? 1 : 0;
                    leaves.nanoseconds += spent;
                }
                auto &by_variables = stats.by_variables[variables];
                ++by_variables.candidates;
                by_variables.solved += solved ? 1 : 0;
                by_variables.nanoseconds += spent;
                auto &by_origin = stats.by_origin[static_cast< unsigned >(origins[index])];
                ++by_origin.candidates;
                by_origin.solved += solved ? 1 : 0;
                by_origin.nanoseconds += spent;
                if (!classify) {
                    return;
                }
                auto &by_consumer = stats.by_consumer[static_cast< unsigned >(consumer)];
                ++by_consumer.candidates;
                by_consumer.solved += solved ? 1 : 0;
                by_consumer.nanoseconds += spent;
                if (addresses) {
                    ++stats.reaching_pointer_offset;
                    stats.solved_reaching_pointer_offset += solved ? 1 : 0;
                    stats.pointer_offset_nanoseconds += spent;
                }
            };

            // Declined before anything is searched or proved, when the caller asked for
            // that. After `account` so the row still counts it; nothing below has run, so
            // its cost is the zero it reports.
            //
            // **Except the ones that reach an address**, and that exception is what makes
            // the setting worth having. Crossing the loop-carried split with what reads the
            // root, on the same CFG and the same 11 runs:
            //
            //     of the 2597 candidates standing on a loop-carried value
            //       pointer offset   679 candidates   11 rewrites    0.13 s
            //       stored value     542               8 rewrites   29.69 s
            //       compared         398               7 rewrites   24.97 s
            //       call argument    741               7 rewrites    0.16 s
            //       other            237               9 rewrites    0.29 s
            //
            // The expensive ones are not the addresses. Keeping the address-reaching ones
            // costs 0.13 s of the 55.24 s and keeps every rewrite that can make a pointer
            // fold, which for a caller recovering control flow is the whole point of the
            // pass. See `CobraPassOptions::skip_loop_carried_phis`.
            const bool reaches_an_address =
                (consumers & ConsumerBit(CandidateConsumer::kPointerOffset)) != 0;
            if (loop_phi && options_.skip_loop_carried_phis && !reaches_an_address
                && !compares_consumer && cand.tree_size > 16)
            {
                ++stats.declined_loop_carried;
                pass_by();
                account(false);
                // Even when the outer loop-carried root is declined, expose its inner
                // roots so non-loop-carried MBAs nested beneath a loop PHI still simplify.
                if (cand.node_limit == 0 && !cand.inner_roots.empty()) {
                    llvm::SmallVector< llvm::Instruction *, 8 > fresh;
                    for (auto *inner : cand.inner_roots) {
                        if (!attempted.contains({ inner, 0u })) {
                            fresh.push_back(inner);
                        }
                    }
                    if (!fresh.empty()) {
                        auto inners = ExpandMbaCandidate(
                            fresh, options_.min_ast_size, options_.max_vars, options_tag,
                            options_.cost_model, options_.max_tree_nodes, demanded,
                            options_.cut_wide_roots ? options_.max_recut_nodes : 0
                        );
                        for (auto &inner : inners) {
                            if (attempted.insert({ inner.root, inner.node_limit }).second) {
                                queue_key(inner);
                                candidates.push_back(std::move(inner));
                                origins.push_back(CandidateOrigin::kInnerRoot);
                                ++stats.requeued;
                            }
                        }
                    }
                }
                continue;
            }

            // Without an expression there is nothing for the solver to prove
            // the rewrite against, and `VerifyCandidate` turns every such
            // rewrite down: searching for one is time spent on an answer that
            // cannot be used. Treated exactly as that refusal is.
            if (cand.expr == nullptr && options_.z3_verify) {
                ++stats.declined_no_expression;
                account(false);
                record_rejection();
                requeue_retries(allow_loop_recuts);
                continue;
            }

            // A copy: queuing more candidates below can move `keys`.
            const std::string key = keys[index];

            OutcomeCache::Entry outcome;
            bool served_from_cache = false;
            auto verdict           = SolveVerdict::kUnsolved;
            const auto settle_begin = std::chrono::steady_clock::now();
            if (speculation.Enabled()) {
                speculation.Settle(key, stats);
            }
            const uint64_t settle_ns = since(settle_begin);
            const auto solve_begin = std::chrono::steady_clock::now();
            if (auto cached = cache.Find(key)) {
                ++NumOutcomeCacheHits;
                outcome           = std::move(*cached);
                served_from_cache = true;
            } else {
                const bool evicted = cache.WasEvicted(key);
                auto proposal = ProposeRewrite(cand, options_, verdict, stats);
                undecided_refusal = proposal == nullptr && RestedOnUnknown();
                left_for_later    = undecided_refusal;
                outcome = undecided_refusal ? nullptr : cache.Insert(key, std::move(proposal));
                if (evicted) {
                    ++stats.resolved_after_eviction;
                    stats.resolved_after_eviction_nanoseconds += since(solve_begin);
                }
            }
            const uint64_t lookup_or_solve_ns = since(solve_begin);
            spent = settle_ns + lookup_or_solve_ns;
            stats.solve_nanoseconds += spent;
            if (served_from_cache) {
                ++stats.cache_hits;
                stats.cache_nanoseconds += lookup_or_solve_ns;
                if (outcome == nullptr) {
                    ++stats.rejected_cached;
                }
            } else if (outcome == nullptr) {
                stats.rejected_nanoseconds += spent;
                ++(verdict == SolveVerdict::kNotCheaper ? stats.rejected_cost
                                                        : stats.rejected_unsolved);
            } else {
                stats.solved_nanoseconds += spent;
            }
            // `COBRA_DETECT_DEBUG=1`: every candidate and what became of it.
            //
            // The statistics say how many were rejected but not which, and a
            // candidate that is solved on a worker thread arrives at the loop as
            // a cache hit, so neither the counters nor the slow-candidate report
            // can name the expression that did not fold. This line can.
            {
                static const bool trace = std::getenv("COBRA_DETECT_DEBUG") != nullptr;
                if (trace) {
                    llvm::errs() << "cobra: candidate" << *cand.root << "  [cut " << cand.node_limit
                                 << ", tree " << cand.tree.size() << ", vars "
                                 << cand.var_names.size() << "] -> "
                                 << (outcome == nullptr ? "rejected" : "solved")
                                 << (served_from_cache ? " (cached)" : "")
                                 << (outcome == nullptr && !RejectReason().empty()
                                         ? ": " + RejectReason()
                                         : std::string())
                                 << "\n";
                }
            }
            const uint64_t solve_ms = spent / 1000000;
            const bool wide = SlowReport().variable_floor != 0
                && cand.var_names.size() >= SlowReport().variable_floor;
            if (SlowReport().enabled && !served_from_cache
                && (solve_ms >= SlowReport().threshold_ms || wide))
            {
                static uint64_t slow_sequence = 0;
                RecordCandidate(
                    SlowReport().directory, slow_sequence, f, cand, outcome.get(), solve_ms,
                    outcome == nullptr ? "rejected" : "solved"
                );
            }
            // An address expression CoBRA rewrote is one a pass dedicated to
            // addresses could have folded more cheaply, so its shape is written
            // out for that pass to be built against.
            if (addresses && outcome != nullptr && !SlowReport().addresses.empty()) {
                static uint64_t address_sequence = 0;
                if (address_sequence < SlowReport().address_cap) {
                    RecordCandidate(
                        SlowReport().addresses, address_sequence, f, cand, outcome.get(),
                        solve_ms, "reaches an address"
                    );
                }
            }
            if (outcome == nullptr) {
                // Nothing to rewrite here. Leaving the tree unmarked would have
                // the next run rediscover and re-solve it from scratch, which
                // is the dominant cost when a function is re-optimized, so the
                // shape that led nowhere is recorded on the root.
                account(false);
                record_rejection();
                requeue_retries(allow_loop_recuts);
                continue;
            }

            // A proof of this exact question has already run its budget out, so asking it
            // again at the same budget cannot do better - see `OutcomeCache::RecordUnknown`
            // for what that was costing. Handled exactly as a fresh timeout is: the rewrite
            // is not made this run and nothing is recorded against the tree. Asked before
            // the rewrite is built, since nothing it says depends on the IR.
            if (!outcome->verified && cache.WasUnknown(key, ProofBudgetScale(cand, options_))) {
                ++stats.solver_unknown_skipped;
                ++stats.rejected_unverified;
                left_for_later = true;
                account(false);
                requeue_retries(allow_loop_recuts);
                continue;
            }

            // Build variable index map for aux var elimination.
            // real_vars may be a subset of var_names with
            // reindexed positions.
            // By position, never by name: see `CandidateOutcome::real_var_positions`.
            std::vector< uint32_t > var_map;
            const auto &real_vars  = outcome->real_vars;
            const auto &positions  = outcome->real_var_positions;
            bool identity          = positions.size() == cand.var_names.size();
            for (uint32_t i = 0; identity && i < positions.size(); ++i) {
                identity = positions[i] == i;
            }
            if (!real_vars.empty() && !identity) {
                var_map = positions;
            }

            const bool by_tree        = PricedByTree(cand, options_);
            const uint32_t budget     = Budget(cand, options_);
            const uint32_t tree_budget =
                ReadWiderThanItsRoot(cand) && cand.own_width_tree_size != 0 ? cand.own_width_tree_size
                                                                            : cand.tree_size;
            const size_t rebuilt_gep  = ByteGepOf(cand.root) != nullptr ? 1 : 0;
            const bool is_addr_or_cmp = addresses || compares_consumer;
            const bool for_readers_pre = !cand.reader_uses.empty();

            // Pre-rebuild over-budget check under ALL cost models (`kTreeInstructions`
            // and `kDyingInstructions`): reject cached outcomes whose observed minimum
            // IR operator floor already cannot fit the budget before invoking
            // `ReconstructIr`.
            const uint32_t floor_ops =
                outcome->observed_min_ops.value.load(std::memory_order_relaxed);
            const uint32_t floor_added =
                outcome->observed_min_added_ops.value.load(std::memory_order_relaxed);
            // Leaves with known-zero / known-one bits allow `IRReconstructor` to elide
            // implied `&` / `|` masks that another candidate sharing this cache key
            // (with unmasked raw leaves) had to emit; discount those elidable masks
            // before rejecting on the cached floor.
            uint32_t elidable_masks = 0;
            for (const LeafBits &lb : cand.leaf_bits) {
                if (lb.zero != 0) {
                    ++elidable_masks;
                }
                if (lb.one != 0) {
                    ++elidable_masks;
                }
            }
            const uint32_t adj_floor_ops = floor_ops == UINT32_MAX
                ? UINT32_MAX
                : (floor_ops > elidable_masks ? floor_ops - elidable_masks : 0U);
            const uint32_t adj_floor_added = floor_added == UINT32_MAX
                ? UINT32_MAX
                : (floor_added > elidable_masks ? floor_added - elidable_masks : 0U);
            const size_t extra_ops =
                cand.sum_residual.size() + rebuilt_gep
                + (cand.slice_extension != SliceExtension::kNone ? 1 : 0)
                + (cand.slice_width != 0 ? 1 : 0);

            if (by_tree) {
                if (adj_floor_ops != UINT32_MAX
                    && static_cast< size_t >(adj_floor_ops) + cand.sum_residual.size() + rebuilt_gep >= budget)
                {
                    ++NumSkippedCost;
                    ++stats.rejected_budget;
                    if (served_from_cache) {
                        ++stats.cached_over_budget;
                    } else {
                        ++stats.proved_over_budget;
                        stats.proved_over_budget_nanoseconds += spent;
                    }
                    account(false);
                    record_rejection();
                    requeue_retries(/*allow_recuts=*/allow_loop_recuts);
                    continue;
                }
            }

            // Under `kDyingInstructions`, compute exact commit-time `live_dying`
            // (exclusively removable instructions in `cand.tree`, ignoring already
            // replaced/retired roots, empty when replacing only `reader_uses`).
            llvm::SmallPtrSet< const llvm::Instruction *, 32 > live_dying;
            if (!by_tree && !for_readers_pre) {
                live_dying.insert(cand.root);
                for (bool growing = true; growing;) {
                    growing = false;
                    for (const auto *ti : cand.tree) {
                        if (live_dying.contains(ti) || retired.contains(ti) || replaced_roots.contains(ti)) {
                            continue;
                        }
                        const bool only_dead_users = llvm::all_of(ti->users(), [&](const llvm::User *u) {
                            const auto *ui = llvm::dyn_cast< llvm::Instruction >(u);
                            return ui != nullptr
                                && (live_dying.contains(ui) || retired.contains(ui)
                                    || replaced_roots.contains(ui));
                        });
                        if (only_dead_users) {
                            live_dying.insert(ti);
                            growing = true;
                        }
                    }
                }
            }
            // Count unpinned non-dying tree nodes that a sibling root's rewrite
            // could free alongside this root (for multi-root deadlock breaking).
            size_t pre_recoverable_budget = live_dying.size();
            if (!by_tree && !for_readers_pre && live_dying.size() < cand.tree.size()) {
                llvm::SmallPtrSet< const llvm::Instruction *, 32 > tree_set(
                    cand.tree.begin(), cand.tree.end()
                );
                for (const auto *inst : cand.tree) {
                    if (live_dying.contains(inst)) {
                        continue;
                    }
                    const bool pinned_externally = llvm::any_of(inst->users(), [&](const llvm::User *u) {
                        const auto *ui = llvm::dyn_cast< llvm::Instruction >(u);
                        if (ui == nullptr || tree_set.contains(ui) || retired.contains(ui)
                            || replaced_roots.contains(ui))
                        {
                            return false;
                        }
                        return llvm::isa< llvm::StoreInst, llvm::CallBase, llvm::ReturnInst,
                                          llvm::AtomicRMWInst, llvm::AtomicCmpXchgInst >(ui);
                    });
                    if (!pinned_externally) {
                        ++pre_recoverable_budget;
                    }
                }
            }
            const bool deadlock_approved =
                deadlock_approved_roots.contains({ cand.root, cand.node_limit });
            if (!by_tree && !deadlock_approved) {
                // Under strict monotonicity (`added_insns <= removed_insns`),
                // `for_readers_pre` (`live_dying.empty()`) can only succeed via
                // `zero_add_fold` (`added_insns == 0`).
                const bool reader_over =
                    for_readers_pre
                    && (extra_ops > 0
                        || (adj_floor_added != UINT32_MAX && adj_floor_added > 0));
                const bool may_defer_shared =
                    !for_readers_pre && pre_recoverable_budget > live_dying.size()
                    && extra_ops + 2 <= pre_recoverable_budget;
                const bool guaranteed_over =
                    !for_readers_pre && !may_defer_shared && extra_ops > 0
                    && (extra_ops > live_dying.size()
                        || (extra_ops == live_dying.size()
                            && (extra_ops > 2 || extra_ops + 2 > tree_budget)));
                bool floor_over = false;
                if (!for_readers_pre && adj_floor_ops != UINT32_MAX && adj_floor_added != UINT32_MAX) {
                    const size_t min_tree  = static_cast< size_t >(adj_floor_ops) + extra_ops;
                    const size_t min_added = static_cast< size_t >(adj_floor_added) + extra_ops;
                    const bool can_zero_add = min_added == 0;
                    const bool can_strict_shrink = min_added < live_dying.size();
                    const bool can_neutral_collapse =
                        min_added <= live_dying.size() && min_added <= 2
                        && min_tree + 2 <= tree_budget;
                    const bool can_defer_shared =
                        may_defer_shared && min_tree + 2 <= pre_recoverable_budget
                        && min_added < pre_recoverable_budget;
                    floor_over = !can_zero_add && !can_strict_shrink && !can_neutral_collapse
                        && !can_defer_shared;
                }
                if (reader_over || guaranteed_over || floor_over) {
                    ++NumSkippedCost;
                    ++stats.rejected_budget;
                    if (served_from_cache) {
                        ++stats.cached_over_budget;
                    } else {
                        ++stats.proved_over_budget;
                        stats.proved_over_budget_nanoseconds += spent;
                    }
                    account(false);
                    record_rejection();
                    requeue_retries(/*allow_recuts=*/allow_loop_recuts);
                    continue;
                }
            }

            const auto rebuild_begin = std::chrono::steady_clock::now();

            // Everything the builder emits lands between `mark` and the root, so
            // the replacement can be priced in the only currency that matters —
            // instructions — before anything commits to it.
            auto *block         = cand.root->getParent();
            const bool kAtFront = cand.root->getIterator() == block->begin();
            const auto kMark    = kAtFront ? block->end() : std::prev(cand.root->getIterator());

            llvm::IRBuilder<> builder(cand.root);

            // A tree collected through a `freeze` is rewritten without it: the
            // replacement reads the leaves directly. The `freeze` was what made
            // the root defined when the value under it was not, so dropping it
            // would let poison reach a reader that used to be safe from it -
            // the one direction a rewrite may not take.
            //
            // Freezing the leaves restores it at the other end. Reconstruction
            // emits no poison-generating flag of its own, so a replacement built
            // from defined leaves is defined for every input, and a defined
            // value refines whatever the original produced. Leaves already known
            // not to be poison are left alone, which is most of them - a load
            // carrying `!noundef`, an argument declared `noundef` - so this
            // usually costs nothing at all.
            //
            // A `select` asks for the same thing for a different reason: it does
            // not read the arm it does not take, so a leaf under that arm can be
            // poison while the root is not, and the rewrite reads every leaf it
            // names (`select (icmp ult %n, 32), (lshr %x, %n), 0` is defined for
            // every `%n`; a rewrite reading the `lshr` is not). A frozen leaf
            // holds some value, and the rewrite is proved for every value of its
            // leaves, so freezing one cannot change the result.
            //
            // A leaf is frozen the first time the rewrite reads it, not before:
            // one the rewrite does not read would cost an instruction for nothing.
            //
            // An `undef` leaf the rewrite reads more than once is owed one in
            // any tree. Each read of `undef` may see a different value, so
            // `x + x` written for `2 * x` can produce a value the tree never
            // could; read once, the leaf is one value and the proof covers it.
            // Frozen, it is one value however often it is read. Loads the host
            // marks `!noundef` and `noundef` arguments are known not to be
            // `undef`, and so is whatever is computed from them alone, however
            // deep (`NeverUndef`), so this rarely costs anything.
            std::vector< uint32_t > reads(cand.leaf_values.size(), 0);
            if (outcome->boolean_reading) {
                std::vector< const Expr * > distinct;
                std::unordered_multimap< size_t, const Expr * > seen;
                llvm::SmallVector< const Expr *, 32 > pending{ outcome->expr.get() };
                while (!pending.empty()) {
                    const Expr *node = pending.pop_back_val();
                    const size_t hash = std::hash< Expr >{}(*node);
                    const auto range  = seen.equal_range(hash);
                    if (std::any_of(range.first, range.second, [&](const auto &entry) {
                            return ExprStructurallyEqual(*entry.second, *node);
                        }))
                    {
                        continue;
                    }
                    seen.emplace(hash, node);
                    distinct.push_back(node);
                    for (const auto &child : node->children) {
                        pending.push_back(child.get());
                    }
                }
                const auto read = [&](const Expr &node) {
                    if (node.kind == Expr::Kind::kVariable) {
                        const uint32_t leaf = var_map.empty() ? node.var_index : var_map[node.var_index];
                        if (leaf < reads.size()) {
                            ++reads[leaf];
                        }
                    }
                };
                read(*outcome->expr);
                for (const Expr *node : distinct) {
                    for (const auto &child : node->children) {
                        read(*child);
                    }
                }
            } else {
                llvm::SmallVector< const Expr *, 32 > pending{ outcome->expr.get() };
                while (!pending.empty()) {
                    const Expr *node = pending.pop_back_val();
                    if (node->kind == Expr::Kind::kVariable) {
                        const uint32_t leaf = var_map.empty() ? node->var_index : var_map[node->var_index];
                        if (leaf < reads.size()) {
                            ++reads[leaf];
                        }
                    }
                    for (const auto &child : node->children) {
                        pending.push_back(child.get());
                    }
                }
            }
            // The rewrite is built at the root and reads its leaves there, so
            // each one it reads has to be available at the root. A tree read
            // through a transparent phi follows one arm, and a leaf inside that
            // arm - `lshr %x, %s` in the predecessor, as opaque as any other
            // variable shift - is defined on that path only, however surely the
            // other arms compute the same thing. A rewrite that does not read
            // such a leaf is a function of the others, which every arm agrees
            // on, so only the leaves read are asked about.
            {
                const auto available = [&](const llvm::Value *value) {
                    const auto *inst = llvm::dyn_cast< llvm::Instruction >(value);
                    return inst == nullptr || dominators->dominates(inst, cand.root);
                };
                bool reads_unavailable = !llvm::all_of(cand.sum_residual, [&](const auto &summand) {
                    return available(summand.first);
                });
                for (size_t index = 0; !reads_unavailable && index < reads.size(); ++index) {
                    reads_unavailable = reads[index] != 0 && !available(cand.leaf_values[index]);
                }
                if (reads_unavailable) {
                    ++stats.unavailable_leaves;
                    account(false);
                    requeue_retries();
                    continue;
                }
            }

            LeafSupply leaf_supply;
            const bool poison_owed = cand.spans_freeze || cand.spans_select;
            const auto poisoning   = poison_owed ? LeavesPoisoningTheRoot(cand, /*through_both_arms=*/true)
                                                 : llvm::DenseSet< const llvm::Value * >{};
            leaf_supply.values     = cand.leaf_values;
            leaf_supply.freeze_on_use.reserve(cand.leaf_values.size());
            bool freeze_leaves = false;
            llvm::SmallPtrSet< const llvm::Value *, 32 > never_undef;
            for (size_t index = 0; index < cand.leaf_values.size(); ++index) {
                auto *leaf        = cand.leaf_values[index];
                const bool poison = poison_owed && !poisoning.contains(leaf)
                    && !llvm::isGuaranteedNotToBePoison(leaf);
                const bool undef  = reads[index] > 1 && !llvm::isGuaranteedNotToBeUndef(leaf)
                    && !NeverUndef(leaf, never_undef);
                const bool freeze = options_.leaf_freezing == LeafFreezing::kAcrossFreeze
                    ? cand.spans_freeze && !llvm::isGuaranteedNotToBePoison(leaf)
                    : poison || undef;
                leaf_supply.freeze_on_use.push_back(freeze);
                freeze_leaves |= freeze;
            }

            // What the function already computes is read, not built again. A
            // flagged instruction of the tree can be read where the root was
            // poison whenever it was; the frozen leaves of a tree that spans a
            // `freeze` are new values nothing reads yet, so there the question
            // does not come up.
            IrReuse reuse;
            llvm::SmallPtrSet< const llvm::Instruction *, 32 > poisons_root;
            reuse.before     = cand.root;
            reuse.dominators = dominators;
            reuse.replaced   = &replaced_roots;
            if (cand.poison_reaches_root) {
                poisons_root.insert(cand.tree.begin(), cand.tree.end());
            } else {
                // Even when a tree spans a `select` or `freeze`, instructions above
                // that barrier still unconditionally propagate poison to `cand.root`
                // and may safely be reused with their existing flags.
                const llvm::SmallPtrSet< const llvm::Instruction *, 32 > tree_insts(
                    cand.tree.begin(), cand.tree.end()
                );
                llvm::SmallVector< const llvm::Instruction *, 32 > work{ cand.root };
                while (!work.empty()) {
                    const auto *cur = work.pop_back_val();
                    if (!tree_insts.contains(cur) || !poisons_root.insert(cur).second) {
                        continue;
                    }
                    if (llvm::isa< llvm::FreezeInst >(cur) || llvm::isa< llvm::PHINode >(cur)) {
                        continue;
                    }
                    if (const auto *sel = llvm::dyn_cast< llvm::SelectInst >(cur)) {
                        if (const auto *cond = llvm::dyn_cast< llvm::Instruction >(sel->getCondition())) {
                            work.push_back(cond);
                        }
                        continue;
                    }
                    for (const llvm::Value *op : cur->operands()) {
                        if (const auto *op_inst = llvm::dyn_cast< llvm::Instruction >(op)) {
                            work.push_back(op_inst);
                        }
                    }
                }
            }
            if (!poisons_root.empty()) {
                reuse.poisons_root = &poisons_root;
            }

            // CoBRA measures its own output against the candidate's Expr, which
            // has already lost the sharing the IR had. Held to that yardstick a
            // single add reading two values computed elsewhere looks like the
            // whole cone beneath it, and expanding it into a polynomial reads as
            // progress. Pricing it in instructions is what the rewrite is really
            // worth; which instructions count is the caller's call.
            llvm::SmallVector< llvm::Instruction *, 16 > emitted;
            const auto discard_rewrite = [&] {
                for (auto *dead : llvm::reverse(emitted)) {
                    if (dead->use_empty()) {
                        dead->eraseFromParent();
                    }
                }
            };
            const LeafSupply leaves_as_given = leaf_supply;
            llvm::Value *new_val = nullptr;
            size_t charged       = 0;
            size_t cost          = 0;
            bool fits_budget     = false;
            const uint32_t effective_budget =
                by_tree ? budget : static_cast< uint32_t >(live_dying.size());
            // With `two_valued_selects` the rewrite is built with its two-valued
            // terms as `select`s first, and where that is over the budget - the
            // arithmetic was there to read, and the `select` is not - built again
            // as the expression spells it.
            for (unsigned attempt = 0; attempt < 2; ++attempt) {
                const bool two_valued = options_.two_valued_selects && attempt == 0;
                if (attempt != 0) {
                    discard_rewrite();
                    emitted.clear();
                    reuse.reused.clear();
                    reuse.created.clear();
                    reuse.seen.clear();
                    reuse.found = 0;
                    leaf_supply = leaves_as_given;
                }
                // A root read wider than its type, rewritten into what computes
                // its low bits from the low bits of its leaves, is built at its own
                // width: `lo + 1` and not `trunc (zext lo + 1)`.
                const uint32_t own_width = cand.root->getType()->isIntegerTy()
                    ? cand.root->getType()->getIntegerBitWidth()
                    : 0;
                const bool narrow = ReadWiderThanItsRoot(cand) && ReadsLowBitsOnly(*outcome->expr);
                new_val = ReconstructIr(
                    *outcome->expr, cand, builder, var_map, freeze_leaves ? &leaf_supply : nullptr,
                    &reuse, outcome->boolean_reading, two_valued, narrow ? own_width : 0
                );

                // A root read wider than its type (`read_narrow_roots_wide`) was proved
                // on its own bits, held zero-extended at the width of what it reads:
                // what replaces it is the rewrite truncated back. An extension of a
                // value no wider than the root is the extension of that value, which
                // costs nothing more. Built here, so it is priced with the rest.
                if (new_val != nullptr && cand.slice_extension == SliceExtension::kNone
                    && !cand.root->getType()->isIntegerTy(1) && cand.root->getType()->isIntegerTy()
                    && new_val->getType()->isIntegerTy()
                    && new_val->getType()->getIntegerBitWidth() > cand.root->getType()->getIntegerBitWidth())
                {
                    auto *root_type = cand.root->getType();
                    auto *cast      = llvm::dyn_cast< llvm::CastInst >(new_val);
                    if (cast != nullptr
                        && (cast->getOpcode() == llvm::Instruction::ZExt
                            || cast->getOpcode() == llvm::Instruction::SExt)
                        && cast->getOperand(0)->getType()->getIntegerBitWidth()
                            <= root_type->getIntegerBitWidth())
                    {
                        auto *source = cast->getOperand(0);
                        new_val      = source->getType() == root_type ? source
                                 : cast->getOpcode() == llvm::Instruction::ZExt
                                 ? builder.CreateZExt(source, root_type, "cobra.narrow")
                                 : builder.CreateSExt(source, root_type, "cobra.narrow");
                        // The wide extension, built for this rewrite alone, goes.
                        if (cast->use_empty() && reuse.created.contains(cast)) {
                            reuse.created.erase(cast);
                            cast->eraseFromParent();
                        }
                    } else if (auto *sel = llvm::dyn_cast< llvm::SelectInst >(new_val);
                               sel != nullptr && reuse.created.contains(sel) && sel->use_empty()
                               && llvm::isa< llvm::ConstantInt >(sel->getTrueValue())
                               && llvm::isa< llvm::ConstantInt >(sel->getFalseValue()))
                    {
                        const uint32_t root_bw = root_type->getIntegerBitWidth();
                        const uint64_t rmask   = Bitmask(root_bw);
                        const uint64_t tv =
                            llvm::cast< llvm::ConstantInt >(sel->getTrueValue())->getZExtValue() & rmask;
                        const uint64_t fv =
                            llvm::cast< llvm::ConstantInt >(sel->getFalseValue())->getZExtValue() & rmask;
                        llvm::Value *cond = sel->getCondition();
                        if (tv == fv) {
                            new_val = llvm::ConstantInt::get(root_type, tv);
                        } else if (fv == 0 && tv == 1) {
                            new_val = builder.CreateZExt(cond, root_type, "cobra.narrow");
                        } else if (fv == 0 && tv == rmask) {
                            new_val = builder.CreateSExt(cond, root_type, "cobra.narrow");
                        } else {
                            new_val = builder.CreateSelect(
                                cond, llvm::ConstantInt::get(root_type, tv),
                                llvm::ConstantInt::get(root_type, fv), "cobra.narrow"
                            );
                        }
                        reuse.created.erase(sel);
                        sel->eraseFromParent();
                    } else {
                        new_val = builder.CreateTrunc(new_val, root_type, "cobra.narrow");
                    }
                }

                // A slice was searched and proved on the low bits of its root, so
                // what replaces the root is the extension the claim named
                // (`SliceToRead`): the rewrite of the bits read, widened back to
                // the root's type. Built here, before the emitted instructions are
                // gathered, so the cast is priced with the rest of the rewrite -
                // and it is the one instruction the whole reading costs, against a
                // tree the other width could not fold at all.
                if (new_val != nullptr && cand.slice_extension != SliceExtension::kNone) {
                    auto *wide_ty = cand.root->getType()->isIntegerTy()
                        ? cand.root->getType()
                        : llvm::Type::getIntNTy(cand.root->getContext(), cand.bitwidth);
                    if (cand.slice_width != 0
                        && cand.slice_width < new_val->getType()->getIntegerBitWidth())
                    {
                        auto *narrow_ty =
                            llvm::Type::getIntNTy(cand.root->getContext(), cand.slice_width);
                        new_val = builder.CreateTrunc(new_val, narrow_ty, "cobra.slice.trunc");
                    }
                    if (new_val->getType() != wide_ty) {
                        new_val = builder.CreateCast(
                            cand.slice_extension == SliceExtension::kZero ? llvm::Instruction::ZExt
                                                                          : llvm::Instruction::SExt,
                            new_val, wide_ty, "cobra.slice"
                        );
                    }
                }

                // And the summands the candidate left out of the root's sum
                // (`SumGroupSliceMbaCandidates`): the group is what the search
                // answered, the residual is the rest of the root's value, and the
                // root is the two added. The summands are read from the IR that
                // already computes them - they are operands of the sum chain, so
                // they dominate the root - and no flag is carried over: the sum is
                // re-associated, so the intermediate values are not the ones the
                // old chain's `nsw` and `nuw` were asserted of. Built here, before
                // the emitted instructions are gathered, so every one of them is
                // priced with the rest of the rewrite.
                if (new_val != nullptr) {
                    for (const auto &[term, negated] : cand.sum_residual) {
                        new_val = negated ? builder.CreateSub(new_val, term, "cobra.sum")
                                          : builder.CreateAdd(new_val, term, "cobra.sum");
                    }
                }

                // A condition root (`read_conditions`) was read as the 0 or 1 its
                // comparison yields, at the width of what it compares, and proved on
                // that one bit. Convert back to `i1` here before gathering `emitted`
                // so any `trunc` is priced within the budget and any newly-built wide
                // cast that becomes dead is cleaned up immediately.
                if (new_val != nullptr && cand.root->getType()->isIntegerTy(1)
                    && !new_val->getType()->isIntegerTy(1))
                {
                    llvm::Value *bit = nullptr;
                    if (auto *cast = llvm::dyn_cast< llvm::CastInst >(new_val);
                        cast != nullptr
                        && (cast->getOpcode() == llvm::Instruction::ZExt
                            || cast->getOpcode() == llvm::Instruction::SExt)
                        && cast->getOperand(0)->getType()->isIntegerTy(1))
                    {
                        bit     = cast->getOperand(0);
                        new_val = bit;
                        if (cast->use_empty() && reuse.created.contains(cast)) {
                            reuse.created.erase(cast);
                            cast->eraseFromParent();
                        }
                    } else {
                        new_val = builder.CreateTrunc(new_val, cand.root->getType(), "cobra.cond");
                    }
                }

                for (auto it = kAtFront ? block->begin() : std::next(kMark); &*it != cand.root;
                     ++it)
                {
                    emitted.push_back(&*it);
                }

                // Record minimum base op floor for future pre-rebuild over-budget skips.
                if (!freeze_leaves && cand.sum_residual.empty()
                    && cand.slice_extension == SliceExtension::kNone && !ReadWiderThanItsRoot(cand)
                    && !cand.root->getType()->isIntegerTy(1))
                {
                    uint32_t leaf_casts_needed = 0;
                    for (size_t li = 0; li < cand.leaf_values.size(); ++li) {
                        if (reads[li] != 0
                            && !cand.leaf_values[li]->getType()->isIntegerTy(cand.bitwidth))
                        {
                            ++leaf_casts_needed;
                        }
                    }
                    const uint32_t total_ops =
                        static_cast< uint32_t >(emitted.size() + reuse.reused.size());
                    const uint32_t base_ops =
                        total_ops > leaf_casts_needed ? (total_ops - leaf_casts_needed) : 0U;
                    uint32_t prev = outcome->observed_min_ops.value.load(std::memory_order_relaxed);
                    while (base_ops < prev
                           && !outcome->observed_min_ops.value.compare_exchange_weak(
                               prev, base_ops, std::memory_order_relaxed
                           ))
                    {}
                    const uint32_t emitted_ops = static_cast< uint32_t >(emitted.size());
                    const uint32_t base_added =
                        emitted_ops > leaf_casts_needed ? (emitted_ops - leaf_casts_needed) : 0U;
                    uint32_t prev_added =
                        outcome->observed_min_added_ops.value.load(std::memory_order_relaxed);
                    while (base_added < prev_added
                           && !outcome->observed_min_added_ops.value.compare_exchange_weak(
                               prev_added, base_added, std::memory_order_relaxed
                           ))
                    {}
                }

                charged = 0;
                llvm::SmallPtrSet< const llvm::Instruction *, 32 > kept;
                {
                    const auto &budgeted =
                        ReadWiderThanItsRoot(cand) && cand.own_width_tree_size != 0
                        ? cand.own_width_tree
                        : cand.priced_tree;
                    llvm::SmallPtrSet< const llvm::Instruction *, 32 > counted;
                    if (by_tree) {
                        counted.insert(budgeted.begin(), budgeted.end());
                    }
                    const llvm::SmallPtrSet< const llvm::Instruction *, 16 > built(
                        emitted.begin(), emitted.end()
                    );
                    llvm::SmallVector< const llvm::Instruction *, 16 > work;
                    // The root itself goes, whatever reads it back round a loop.
                    const auto keep = [&](const llvm::Value *value, bool always) {
                        const auto *inst = llvm::dyn_cast< llvm::Instruction >(value);
                        if (inst == nullptr || inst == cand.root || built.contains(inst)
                            || reuse.created.contains(inst))
                        {
                            return;
                        }
                        const bool priced = always
                            || (by_tree ? counted.contains(inst)
                                        : (live_dying.contains(inst) || retired.contains(inst)));
                        if (priced && kept.insert(inst).second) {
                            work.push_back(inst);
                        }
                    };
                    // In the whole expression every instruction read is part of
                    // it, wherever it was computed.
                    for (const auto *read : reuse.reused) {
                        keep(read, by_tree);
                    }
                    for (const auto *inst : emitted) {
                        for (const llvm::Value *operand : inst->operands()) {
                            keep(operand, false);
                        }
                    }
                    while (!work.empty()) {
                        for (const llvm::Value *operand : work.pop_back_val()->operands()) {
                            keep(operand, false);
                        }
                    }
                    charged = kept.size();
                }
                cost = emitted.size() + charged + rebuilt_gep;
                auto is_non_pow2_mul = [](const llvm::Instruction *inst) {
                    if (inst->getOpcode() != llvm::Instruction::Mul) {
                        return false;
                    }
                    for (unsigned op = 0; op < 2; ++op) {
                        if (const auto *ci = llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(op))) {
                            const uint64_t v = ci->getZExtValue();
                            if (v == 0 || (v & (v - 1)) == 0) {
                                return false;
                            }
                        }
                    }
                    return true;
                };
                if (by_tree) {
                    fits_budget = cost < budget;
                    // Reject marginal rewrites that trade cheap ALU ops for extra
                    // non-power-of-2 multiplies (e.g., distributing `c * (b + p1)`
                    // into `c*b + c*p1` instead of keeping `c * bb`).
                    if (fits_budget && cost + 2 >= budget) {
                        size_t new_muls = 0;
                        for (const auto *inst : emitted) {
                            if (is_non_pow2_mul(inst)) {
                                ++new_muls;
                            }
                        }
                        if (new_muls > 0) {
                            size_t tree_muls = 0;
                            for (const auto *inst : cand.tree) {
                                if (is_non_pow2_mul(inst)) {
                                    ++tree_muls;
                                }
                            }
                            if (new_muls > tree_muls) {
                                fits_budget = false;
                            }
                        }
                    }
                } else {
                    const size_t added_insns = emitted.size() + rebuilt_gep;
                    const size_t removed_insns =
                        live_dying.size() > charged ? (live_dying.size() - charged) : 0;
                    size_t new_muls = 0;
                    bool all_new_muls_const = true;
                    for (const auto *inst : emitted) {
                        if (is_non_pow2_mul(inst)) {
                            ++new_muls;
                            all_new_muls_const = all_new_muls_const
                                && (llvm::isa< llvm::ConstantInt >(inst->getOperand(0))
                                    || llvm::isa< llvm::ConstantInt >(inst->getOperand(1)));
                        }
                    }
                    size_t removed_muls = 0;
                    for (const auto *inst : live_dying) {
                        if (!kept.contains(inst) && is_non_pow2_mul(inst)) {
                            ++removed_muls;
                        }
                    }
                    const bool mul_ok = new_muls <= removed_muls
                        || (all_new_muls_const && removed_insns >= added_insns + 3);
                    const bool strict_shrink = added_insns < removed_insns && mul_ok;
                    const bool zero_add_fold =
                        added_insns == 0 && charged == 0 && new_val != nullptr && new_val != cand.root;
                    // Break shared-DAG deadlocks under `kDyingInstructions`: when two
                    // roots share an obfuscated MBA sub-tree, neither root alone sees the
                    // shared sub-tree as dying. Only count non-dying tree instructions as
                    // potentially recoverable if none of their external users directly pins
                    // them (store/call/atomic/terminator); instructions directly stored or
                    // escaped will stay alive regardless, so rewriting at neutral cost
                    // around them cannot shrink the function.
                    size_t recoverable_budget = live_dying.size();
                    if (!for_readers_pre) {
                        llvm::SmallPtrSet< const llvm::Instruction *, 32 > tree_set(
                            cand.tree.begin(), cand.tree.end()
                        );
                        for (const auto *inst : cand.tree) {
                            if (live_dying.contains(inst)) {
                                continue;
                            }
                            const bool pinned_externally = llvm::any_of(inst->users(), [&](const llvm::User *u) {
                                const auto *ui = llvm::dyn_cast< llvm::Instruction >(u);
                                if (ui == nullptr || tree_set.contains(ui) || retired.contains(ui)
                                    || replaced_roots.contains(ui))
                                {
                                    return false;
                                }
                                return llvm::isa< llvm::StoreInst, llvm::CallBase, llvm::ReturnInst,
                                                  llvm::AtomicRMWInst, llvm::AtomicCmpXchgInst >(ui);
                            });
                            if (!pinned_externally) {
                                ++recoverable_budget;
                            }
                        }
                    } else {
                        recoverable_budget = tree_budget;
                    }
                    const size_t tree_cost = emitted.size() + reuse.reused.size() + rebuilt_gep;
                    // Strict monotonicity under `kDyingInstructions`: never accept net
                    // instruction growth (`added_insns > removed_insns`), eliminating
                    // CoBRA <-> EFLAGS <-> InstCombine oscillation while still breaking
                    // shared-DAG deadlocks via strictly tree-shrinking neutral collapses
                    // (`added_insns <= removed_insns` and `tree_cost + 2 <= tree_budget`).
                    const bool neutral_tree_collapse =
                        added_insns <= removed_insns && new_muls <= removed_muls
                        && tree_cost + 2 <= tree_budget
                        && ((is_addr_or_cmp && added_insns <= 2 && new_muls == 0 && tree_budget >= 3)
                            || (recoverable_budget > live_dying.size()
                                && tree_cost + 2 <= recoverable_budget
                                && added_insns <= 2 && new_muls == 0 && recoverable_budget >= 4));
                    const bool cluster_approved =
                        deadlock_approved && !for_readers_pre && tree_cost < recoverable_budget
                        && added_insns < recoverable_budget;
                    fits_budget =
                        strict_shrink || zero_add_fold || neutral_tree_collapse || cluster_approved;
                }
                // Never accept a literal no-op rebuild that re-emits the exact same
                // instruction (opcode, type, predicate, and operands) as `cand.root`,
                // or converts a 1-step `gep i8, (inttoptr X), Y` into `inttoptr(add X, Y)`
                // (which ping-pongs with InstCombine).
                if (fits_budget) {
                    bool is_noop_rebuild = (emitted.empty() && new_val == cand.root);
                    if (!is_noop_rebuild && emitted.size() == 1 && new_val == emitted[0]
                        && cand.root != nullptr)
                    {
                        const llvm::Instruction *built = emitted[0];
                        const llvm::Instruction *root  = cand.root;
                        if (const auto *root_gep = ByteGepOf(root)) {
                            if (const auto *itp =
                                    llvm::dyn_cast< llvm::IntToPtrInst >(root_gep->getPointerOperand());
                                itp != nullptr && built->getOpcode() == llvm::Instruction::Add)
                            {
                                const llvm::Value *b0 = built->getOperand(0);
                                const llvm::Value *b1 = built->getOperand(1);
                                const llvm::Value *r0 = itp->getOperand(0);
                                const llvm::Value *r1 = root_gep->getOperand(1);
                                if ((b0 == r0 && b1 == r1) || (b0 == r1 && b1 == r0)) {
                                    is_noop_rebuild = true;
                                }
                            }
                        }
                        if (!is_noop_rebuild && built->getOpcode() == root->getOpcode()
                            && built->getType() == root->getType()
                            && built->getNumOperands() == root->getNumOperands())
                        {
                            if (const auto *bc = llvm::dyn_cast< llvm::ICmpInst >(built)) {
                                const auto *rc = llvm::cast< llvm::ICmpInst >(root);
                                is_noop_rebuild =
                                    (bc->getPredicate() == rc->getPredicate()
                                     && bc->getOperand(0) == rc->getOperand(0)
                                     && bc->getOperand(1) == rc->getOperand(1))
                                    || (bc->getSwappedPredicate() == rc->getPredicate()
                                        && bc->getOperand(0) == rc->getOperand(1)
                                        && bc->getOperand(1) == rc->getOperand(0));
                            } else {
                                const auto *bi = llvm::dyn_cast< llvm::IntrinsicInst >(built);
                                const auto *ri = llvm::dyn_cast< llvm::IntrinsicInst >(root);
                                if ((bi == nullptr && ri == nullptr)
                                    || (bi != nullptr && ri != nullptr
                                        && bi->getIntrinsicID() == ri->getIntrinsicID()))
                                {
                                    bool exact_ops = true;
                                    for (unsigned i = 0; i < built->getNumOperands(); ++i) {
                                        if (built->getOperand(i) != root->getOperand(i)) {
                                            exact_ops = false;
                                            break;
                                        }
                                    }
                                    if (exact_ops
                                        || (root->isCommutative() && root->getNumOperands() == 2
                                            && built->getOperand(0) == root->getOperand(1)
                                            && built->getOperand(1) == root->getOperand(0)))
                                    {
                                        is_noop_rebuild = true;
                                    }
                                }
                            }
                        }
                    }
                    if (is_noop_rebuild) {
                        fits_budget = false;
                    }
                }
                if (fits_budget && IsSharedCutLimit(cand.node_limit)) {
                    if (const auto cap_it = shared_cut_min_savings.find(cand.root);
                        cap_it != shared_cut_min_savings.end())
                    {
                        const int64_t sc_savings =
                            static_cast< int64_t >(by_tree ? cand.tree_size : live_dying.size())
                            - static_cast< int64_t >(emitted.size());
                        if (sc_savings <= cap_it->second) {
                            fits_budget = false;
                        }
                    }
                }
                const bool emitted_select = llvm::any_of(emitted, [](const llvm::Instruction *inst) {
                    return llvm::isa< llvm::SelectInst >(inst);
                });
                if (fits_budget || !two_valued || !emitted_select) {
                    break;
                }
            }

            if (!fits_budget) {
                if (DetectDebug() && std::getenv("COBRA_BOOLEAN_DEBUG") != nullptr) {
                    for (const auto *inst : emitted) {
                        llvm::errs() << "    built" << *inst << "\n";
                    }
                    for (const auto *inst : reuse.reused) {
                        llvm::errs() << "    read " << *inst << "\n";
                    }
                }
                discard_rewrite();
                // Multi-root `kDyingInstructions` deadlock check: if this root failed
                // solely because internal nodes are shared with unpinned sibling(s),
                // defer it and check whether a connected cluster of deferred siblings
                // strictly shrinks total IR count (`joint_added < joint_dying.size()`).
                if (!by_tree && !for_readers_pre && !deadlock_approved
                    && pre_recoverable_budget > live_dying.size()
                    && emitted.size() + reuse.reused.size() + rebuilt_gep + 2 <= pre_recoverable_budget
                    && emitted.size() + rebuilt_gep < pre_recoverable_budget
                    && deferred_shared.size() < 64)
                {
                    const bool already_deferred = llvm::any_of(
                        deferred_shared, [&](const DeferredSharedCandidate &d) {
                            return d.root == cand.root;
                        }
                    );
                    if (!already_deferred) {
                        DeferredSharedCandidate entry;
                        entry.index       = index;
                        entry.root        = cand.root;
                        entry.node_limit  = cand.node_limit;
                        entry.added_insns = emitted.size() + rebuilt_gep;
                        entry.tree_set.insert(cand.tree.begin(), cand.tree.end());
                        deferred_shared.push_back(std::move(entry));

                        // BFS connected component of live deferred entries sharing tree nodes.
                        llvm::SmallVector< size_t, 8 > cluster{ deferred_shared.size() - 1 };
                        llvm::SmallDenseSet< size_t, 8 > in_cluster{ deferred_shared.size() - 1 };
                        for (size_t ci = 0; ci < cluster.size(); ++ci) {
                            const auto &cur = deferred_shared[cluster[ci]];
                            for (size_t other = 0; other < deferred_shared.size(); ++other) {
                                if (in_cluster.contains(other) || deferred_shared[other].re_enqueued) {
                                    continue;
                                }
                                auto *oroot = deferred_shared[other].root;
                                if (oroot == nullptr || oroot->use_empty()
                                    || replaced_roots.contains(oroot) || retired.contains(oroot))
                                {
                                    continue;
                                }
                                const bool shares = llvm::any_of(
                                    deferred_shared[other].tree_set,
                                    [&](const llvm::Instruction *inst) {
                                        return cur.tree_set.contains(inst);
                                    }
                                );
                                if (shares) {
                                    in_cluster.insert(other);
                                    cluster.push_back(other);
                                }
                            }
                        }

                        if (cluster.size() >= 2) {
                            llvm::SmallPtrSet< const llvm::Instruction *, 32 > union_tree;
                            llvm::SmallPtrSet< const llvm::Instruction *, 32 > joint_dying;
                            size_t joint_added = 0;
                            for (size_t cidx : cluster) {
                                const auto &de = deferred_shared[cidx];
                                union_tree.insert(de.tree_set.begin(), de.tree_set.end());
                                joint_dying.insert(de.root);
                                joint_added += de.added_insns;
                            }
                            for (bool growing = true; growing;) {
                                growing = false;
                                for (const auto *ti : union_tree) {
                                    if (joint_dying.contains(ti) || retired.contains(ti)
                                        || replaced_roots.contains(ti))
                                    {
                                        continue;
                                    }
                                    const bool all_dead = llvm::all_of(ti->users(), [&](const llvm::User *u) {
                                        const auto *ui = llvm::dyn_cast< llvm::Instruction >(u);
                                        return ui != nullptr
                                            && (joint_dying.contains(ui) || retired.contains(ui)
                                                || replaced_roots.contains(ui));
                                    });
                                    if (all_dead) {
                                        joint_dying.insert(ti);
                                        growing = true;
                                    }
                                }
                            }
                            if (joint_added < joint_dying.size()) {
                                const uint64_t rebuilding = since(rebuild_begin);
                                stats.rebuild_nanoseconds += rebuilding;
                                spent += rebuilding;
                                account(false);
                                llvm::SmallVector< std::pair< MBACandidate, CandidateOrigin >, 8 > to_queue;
                                to_queue.reserve(cluster.size());
                                for (size_t cidx : cluster) {
                                    deferred_shared[cidx].re_enqueued = true;
                                    const size_t cand_idx             = deferred_shared[cidx].index;
                                    auto *croot                       = deferred_shared[cidx].root;
                                    const auto cfp                    = candidates[cand_idx].fingerprint;
                                    deadlock_approved_roots.insert(
                                        { croot, deferred_shared[cidx].node_limit }
                                    );
                                    to_queue.emplace_back(std::move(candidates[cand_idx]), origins[cand_idx]);
                                    candidates[cand_idx].root        = croot;
                                    candidates[cand_idx].fingerprint = cfp;
                                }
                                for (auto &[moved, orig] : to_queue) {
                                    candidates.push_back(std::move(moved));
                                    origins.push_back(orig);
                                    queue_key(candidates.back());
                                }
                                continue;
                            }
                        }
                    }
                }
                ++NumSkippedCost;
                LLVM_DEBUG(
                    llvm::dbgs() << "CoBRA: skipping — rewrite emits " << emitted.size()
                                 << " instructions and keeps " << charged
                                 << " against a budget of " << effective_budget << "\n"
                );
                // The one gate the trace could not name. A candidate the search
                // answered and the budget turned down reads as "solved" beside
                // one whose rewrite reached the function, so a rewrite that is
                // found and then priced out is invisible - which is exactly the
                // case to act on, because it says the answer is there and the
                // reconstruction is what is too expensive.
                if (DetectDebug()) {
                    llvm::errs() << "cobra: priced out" << *cand.root << "  [cut "
                                 << cand.node_limit << "] -> built " << emitted.size()
                                 << ", kept " << charged << ", budget " << effective_budget << "\n";
                }
                const uint64_t rebuilding = since(rebuild_begin);
                stats.rebuild_nanoseconds += rebuilding;
                stats.rejected_nanoseconds += rebuilding;
                spent += rebuilding;
                ++stats.rejected_budget;
                // The rewrites that are found and then turned down are the ones
                // a better reconstruction could still win, so with the report
                // on each is written out with what it came to.
                if (SlowReport().enabled) {
                    static uint64_t budget_sequence = 0;
                    const std::string verdict = "over budget: built " + std::to_string(emitted.size())
                        + ", read " + std::to_string(reuse.reused.size()) + " (" + std::to_string(charged)
                        + " priced), against " + std::to_string(effective_budget);
                    RecordCandidate(
                        SlowReport().directory + "/budget", budget_sequence, f, cand, outcome.get(),
                        since(rebuild_begin) / 1000000, verdict.c_str()
                    );
                }
                if (served_from_cache) {
                    ++stats.cached_over_budget;
                } else {
                    ++stats.proved_over_budget;
                    stats.proved_over_budget_nanoseconds += spent;
                }
                // Under `kTreeInstructions`, cost depends solely on the tree itself;
                // under `kDyingInstructions`, `dying.size()` is folded into the tree's
                // fingerprint. Recording the rejection avoids rebuilding and discarding
                // millions of identical over-budget rewrites across subsequent pass runs.
                account(false);
                record_rejection();
                // Budget rejections keep structural cuts (`SharedCut`, `BoundaryCut`,
                // `InnerRoot`) and allow recuts only for compact non-loop trees.
                requeue_retries(/*allow_recuts=*/allow_loop_recuts && cand.tree_size <= 16);
                continue;
            }

            // For reader-scoped candidates (`ReaderMbaCandidates`), verify at least one
            // target reader use is still live BEFORE paying for SMT verification or
            // inflating `stats.solved`.
            const bool for_readers = !cand.reader_uses.empty();
            // When a full-root rewrite would emit >= 3 new instructions over a tree
            // holding shared internal values, check rung-0 shared-value cut first so
            // an identity that collapses to an existing shared operand reuses it in
            // 0 instructions instead of rebuilding its expanded definition.
            if (cand.node_limit == 0 && !for_readers && emitted.size() >= 3
                && options_.max_shared_cuts > 0 && !shared_cut_checked.contains(cand.root))
            {
                auto shared = SharedCutMbaCandidate(
                    cand, options_.min_ast_size, options_.max_vars, options_.max_shared_cuts,
                    options_tag, options_.cost_model, options_.max_tree_nodes, demanded
                );
                if (!shared.empty()
                    && !attempted.contains({ shared[0].root, shared[0].node_limit }))
                {
                    shared_cut_checked.insert(cand.root);
                    const int64_t full_savings =
                        static_cast< int64_t >(by_tree ? cand.tree_size : live_dying.size())
                        - static_cast< int64_t >(emitted.size());
                    shared_cut_min_savings[cand.root] = full_savings;
                    discard_rewrite();
                    stats.rebuild_nanoseconds += since(rebuild_begin);
                    auto *saved_root      = cand.root;
                    const auto saved_fp   = cand.fingerprint;
                    const auto saved_orig = origins[index];
                    MBACandidate saved_cand = std::move(candidates[index]);
                    candidates[index].root        = saved_root;
                    candidates[index].fingerprint = saved_fp;
                    attempted.insert({ shared[0].root, shared[0].node_limit });
                    candidates.push_back(std::move(shared[0]));
                    origins.push_back(CandidateOrigin::kSharedCut);
                    queue_key(candidates.back());
                    candidates.push_back(std::move(saved_cand));
                    origins.push_back(saved_orig);
                    queue_key(candidates.back());
                    continue;
                }
            }
            llvm::SmallVector< llvm::Use *, 8 > reader_uses;
            if (for_readers) {
                for (llvm::Use *use : cand.reader_uses) {
                    if (use->get() != cand.root) {
                        continue;
                    }
                    if (const auto *reader = llvm::dyn_cast< llvm::Instruction >(use->getUser());
                        reader != nullptr && replaced_roots.contains(reader))
                    {
                        continue;
                    }
                    reader_uses.push_back(use);
                }
                if (reader_uses.empty()) {
                    discard_rewrite();
                    continue;
                }
            }

            // A slice stands on its claim about the root, proved now that a
            // rewrite of it fits (`ExtensionClaim`). The claim is no rewrite,
            // so its verdict is not cached against the slice's key: a later
            // root with the same slice makes its own claim.
            if (cand.slice_extension != SliceExtension::kNone) {
                const auto claim_begin = std::chrono::steady_clock::now();
                const uint32_t claim_width =
                    cand.slice_width != 0 ? cand.slice_width : cand.bitwidth;
                const auto claim = cand.extension_claim == nullptr
                    ? ClaimVerdict::kRefuted
                    : ProveExtensionClaim(
                          *cand.extension_claim, claim_width, cand.slice_extension, options_,
                          stats
                      );
                const uint64_t claiming = since(claim_begin);
                stats.slice_nanoseconds += claiming;
                spent += claiming;
                if (claim != ClaimVerdict::kProved) {
                    discard_rewrite();
                    stats.rebuild_nanoseconds += since(rebuild_begin) - claiming;
                    ++stats.slice_claim_failed;
                    left_for_later = claim == ClaimVerdict::kUnknown;
                    account(false);
                    requeue_retries();
                    continue;
                }
            }

            // The rewrite fits, so it is worth proving now - once per key: the
            // verified rewrite replaces the proposal in the cache, and a failed
            // proof replaces it with the rejection it would always have been.
            uint64_t verifying = 0;
            if (!outcome->verified) {
                const auto verify_begin  = std::chrono::steady_clock::now();
                const uint64_t cpu_begin = ThreadCpuNanoseconds();
                bool unknown             = false;
                auto verified            = VerifyCandidateOrOrdinary(cand, *outcome, options_, stats, &unknown);
                // A proof that did not finish says nothing about the rewrite,
                // so it leaves no trace: neither a null in the cache nor a
                // fingerprint on the root. Both would turn "the solver ran out
                // of time on this thread at this moment" into "this tree has
                // nothing to find", and the second is written into the IR and
                // travels with it - one timeout and the tree is never examined
                // again, however much budget a later run would have given it.
                // A refutation is different and is recorded: the solver found
                // a counterexample, and it will find it again.
                // Read from the proof itself, not inferred from whether the
                // unknown-time counter moved.
                const bool proof_unknown = verified == nullptr && unknown;
                if (cache.WasBackgroundUnknown(key)) {
                    ++(verified != nullptr ? stats.after_background_unknown_proved
                       : proof_unknown     ? stats.after_background_unknown_unknown
                                           : stats.after_background_unknown_refuted);
                    stats.after_background_unknown_nanoseconds += since(verify_begin);
                }
                if (proof_unknown) {
                    // See `HadTheProcessor`.
                    if (HadTheProcessor(since(verify_begin), ThreadCpuNanoseconds() - cpu_begin)) {
                        cache.RecordUnknown(key, ProofBudgetScale(cand, options_));
                    } else {
                        ++stats.unknown_starved;
                    }
                } else if (verified == nullptr) {
                    cache.Refute(key);
                } else {
                    cache.Insert(key, verified);
                }
                verifying = since(verify_begin);
                spent += verifying;
                stats.solve_nanoseconds += verifying;
                if (SlowReport().enabled && verifying / 1000000 >= SlowReport().threshold_ms) {
                    static uint64_t verify_sequence = 0;
                    const char *verdict = verified != nullptr ? "verified"
                        : proof_unknown                       ? "verification unknown"
                                                              : "verification refuted";
                    RecordCandidate(
                        SlowReport().directory + "/verify", verify_sequence, f, cand, outcome.get(),
                        verifying / 1000000, verdict
                    );
                }
                if (verified == nullptr) {
                    // Like a rewrite priced out, one the proof turned down read as
                    // "solved" in the trace and then never reached the function.
                    if (DetectDebug()) {
                        llvm::errs() << "cobra: proof " << (proof_unknown ? "unknown" : "refuted")
                                     << *cand.root << "  [cut " << cand.node_limit << "]"
                                     << (outcome->boolean_reading ? " (boolean reading)" : "")
                                     << (outcome->affine_reading ? " (affine reading)" : "")
                                     << " after " << verifying / 1000000 << " ms\n";
                    }
                    discard_rewrite();
                    const uint64_t rebuilding = since(rebuild_begin) - verifying;
                    stats.rebuild_nanoseconds += rebuilding;
                    stats.rejected_nanoseconds += rebuilding + verifying;
                    spent += rebuilding;
                    ++stats.rejected_unverified;
                    left_for_later = proof_unknown;
                    account(false);
                    if (!proof_unknown) {
                        record_rejection();
                    }
                    requeue_retries();
                    continue;
                }
                stats.solved_nanoseconds += verifying;
                // The ordinary reading answered in place of the reading of the
                // conditions (`VerifyCandidateOrOrdinary`), so what was built is
                // the other rewrite. The candidate is taken again, and served the
                // proved one from the cache.
                if (verified->boolean_reading != outcome->boolean_reading
                    || verified->affine_reading != outcome->affine_reading)
                {
                    if (DetectDebug()) {
                        llvm::errs() << "cobra: proof of the reading unknown or refuted, ordinary rewrite proved"
                                     << *cand.root << "  [cut " << cand.node_limit << "]\n";
                    }
                    discard_rewrite();
                    stats.solve_nanoseconds += since(rebuild_begin) - verifying;
                    taken_again = true;
                    --index;
                    continue;
                }
                outcome = std::move(verified);
            }

            {
                const uint64_t rebuilding = since(rebuild_begin) - verifying;
                stats.rebuild_nanoseconds += rebuilding;
                stats.solved_nanoseconds += rebuilding;
                spent += rebuilding;
                ++stats.solved;
                account(true);
            }

            if (!reuse.reused.empty()) {
                ++stats.rewrites_reusing;
                stats.reused_instructions += reuse.reused.size();
                // What the rewrite would have emitted building everything
                // itself: every lookup that found something, again.
                if (emitted.size() + reuse.found >= budget) {
                    ++stats.rewrites_fit_by_reuse;
                }
            }

            LogRewrite(cand, *outcome, emitted.size(), budget, cost, emitted, reuse.reused);
            // A `ptradd` root was read as the addition of its indices, so what
            // was proved is the sum the chain walks by. The pointer it walks
            // from goes back on here, which makes the replacement a
            // `getelementptr` of the same type as the root rather than a cast.
            if (const auto *ptradd = ByteGepOf(cand.root)) {
                llvm::IRBuilder<> rebuild(cand.root);
                if (ByteGepIntBase(ptradd) != nullptr) {
                    // Preserve `gep(inttoptr(group), residual)` form when a sum-group
                    // rewrite split off a single non-negated residual pointer/offset.
                    llvm::BinaryOperator *res_add = nullptr;
                    llvm::Value *res_term         = nullptr;
                    llvm::Value *group_val        = nullptr;
                    if (cand.sum_residual.size() == 1 && !cand.sum_residual[0].second) {
                        res_add = llvm::dyn_cast< llvm::BinaryOperator >(new_val);
                        if (res_add != nullptr && res_add->getOpcode() == llvm::Instruction::Add
                            && res_add->hasNUses(0) && llvm::is_contained(emitted, res_add))
                        {
                            res_term = cand.sum_residual[0].first;
                            if (res_add->getOperand(1) == res_term) {
                                group_val = res_add->getOperand(0);
                            } else if (res_add->getOperand(0) == res_term) {
                                group_val = res_add->getOperand(1);
                            }
                        }
                    }
                    if (group_val != nullptr && res_term != nullptr) {
                        llvm::Value *base_ptr = rebuild.CreateIntToPtr(group_val, ptradd->getType());
                        new_val = rebuild.CreateGEP(
                            ptradd->getSourceElementType(), base_ptr, { res_term }
                        );
                        emitted.erase(
                            std::remove(emitted.begin(), emitted.end(), res_add), emitted.end()
                        );
                        res_add->eraseFromParent();
                    } else {
                        new_val = rebuild.CreateIntToPtr(new_val, ptradd->getType());
                    }
                } else {
                    new_val = rebuild.CreateGEP(
                        ptradd->getSourceElementType(),
                        ByteGepBase(ptradd), { new_val }
                    );
                }
                // The builder folds a constant base walked by a constant
                // index into a constant expression, which carries no
                // metadata; what it says about the root is then already said
                // by the constant itself.
                if (auto *type = cand.root->getMetadata("pointer-type")) {
                    if (auto *rebuilt = llvm::dyn_cast< llvm::Instruction >(new_val)) {
                        rebuilt->setMetadata("pointer-type", type);
                    }
                }
            }
            // Proved on the demanded bits only: the root's readers whose flags
            // read the rest must lose them (see `DropAssumptionsOfReaders`).
            llvm::SmallVector< llvm::Instruction *, 8 > root_readers;
            if (cand.demanded_mask != Bitmask(cand.bitwidth)) {
                if (for_readers) {
                    for (llvm::Use *use : reader_uses) {
                        if (auto *reader = llvm::dyn_cast< llvm::Instruction >(use->getUser())) {
                            root_readers.push_back(reader);
                        }
                    }
                } else {
                    for (llvm::User *user : cand.root->users()) {
                        if (auto *reader = llvm::dyn_cast< llvm::Instruction >(user)) {
                            root_readers.push_back(reader);
                        }
                    }
                }
            }
            // `propagate_constant_roots`: what reads a root rewritten to a
            // constant or zero-instruction leaf identity (`MBA(x) -> x`), before
            // the replacement takes its readers.
            const bool to_constant =
                options_.propagate_constant_roots && llvm::isa< llvm::ConstantInt >(new_val) && !for_readers;
            const bool to_identity = options_.propagate_constant_roots && !to_constant && !for_readers
                && emitted.empty() && rebuilt_gep == 0 && shared_rereads[cand.root] < 2;
            const bool to_inner_rewrite = !to_constant && !to_identity && !for_readers
                && origins[index] == CandidateOrigin::kInnerRoot;
            llvm::SmallVector< llvm::Instruction *, 8 > constant_readers;
            llvm::SmallVector< llvm::Instruction *, 8 > identity_readers;
            llvm::SmallVector< llvm::Instruction *, 8 > inner_readers;
            if (to_constant) {
                for (llvm::User *user : cand.root->users()) {
                    if (auto *reader = llvm::dyn_cast< llvm::Instruction >(user)) {
                        constant_readers.push_back(reader);
                    }
                }
            } else if (to_identity) {
                for (llvm::User *user : cand.root->users()) {
                    if (auto *reader = llvm::dyn_cast< llvm::Instruction >(user)) {
                        identity_readers.push_back(reader);
                    }
                }
            } else if (to_inner_rewrite) {
                for (llvm::User *user : cand.root->users()) {
                    if (auto *reader = llvm::dyn_cast< llvm::Instruction >(user)) {
                        inner_readers.push_back(reader);
                    }
                }
            }
            llvm::SmallVector< llvm::Instruction *, 32 > demand_seeds;
            demand_seeds.push_back(cand.root);
            if (auto *nvInst = llvm::dyn_cast< llvm::Instruction >(new_val)) {
                demand_seeds.push_back(nvInst);
            }
            for (llvm::Instruction *ti : cand.tree) {
                demand_seeds.push_back(ti);
            }
            for (llvm::Instruction *ei : emitted) {
                demand_seeds.push_back(ei);
            }
            if (for_readers) {
                for (llvm::Use *use : reader_uses) {
                    if (auto *u = llvm::dyn_cast< llvm::Instruction >(use->getUser())) {
                        demand_seeds.push_back(u);
                    }
                    use->set(new_val);
                }
            } else {
                for (llvm::User *user : cand.root->users()) {
                    if (auto *u = llvm::dyn_cast< llvm::Instruction >(user)) {
                        demand_seeds.push_back(u);
                    }
                }
                cand.root->replaceAllUsesWith(new_val);
                replaced_roots.insert(cand.root);
                if (to_identity) {
                    constant_values.insert(cand.root);
                    ++shared_rereads[cand.root];
                }
            }
            // The readers whose operands are all constants now are constants
            // themselves, and so on down the chain. Each is replaced like a
            // root: left in the function, unread, until the run ends, so the
            // trees queued over it see it replaced. A fold to anything but an
            // integer - poison from an operation whose flags the constants
            // break - is left alone, and so is every reader that does not fold:
            // those are where what the constant changes is read.
            llvm::SmallVector< llvm::Instruction *, 8 > constant_frontier;
            if (to_identity) {
                constant_frontier.append(identity_readers.begin(), identity_readers.end());
            } else if (to_inner_rewrite) {
                constant_frontier.append(inner_readers.begin(), inner_readers.end());
            }
            if (to_constant) {
                constant_values.insert(cand.root);
                const llvm::SimplifyQuery query(f.getParent()->getDataLayout());
                for (size_t next = 0; next < constant_readers.size(); ++next) {
                    auto *reader = constant_readers[next];
                    if (replaced_roots.contains(reader)) {
                        continue;
                    }
                    auto *folded =
                        llvm::dyn_cast_or_null< llvm::ConstantInt >(llvm::simplifyInstruction(reader, query));
                    if (folded == nullptr) {
                        constant_frontier.push_back(reader);
                        continue;
                    }
                    demand_seeds.push_back(reader);
                    for (llvm::User *user : reader->users()) {
                        if (auto *next_reader = llvm::dyn_cast< llvm::Instruction >(user)) {
                            constant_readers.push_back(next_reader);
                            demand_seeds.push_back(next_reader);
                        }
                    }
                    reader->replaceAllUsesWith(folded);
                    replaced_roots.insert(reader);
                    constant_values.insert(reader);
                    ++stats.constant_readers_folded;
                }
            }
            // Incrementally invalidate only the demanded-bits cone affected by this
            // rewrite (`LocalDemandedBits::InvalidateAffected`), preserving settled
            // demand across untouched portions of the function.
            demanded_bits.InvalidateAffected(demand_seeds);
            if (!root_readers.empty()) {
                stats.reader_flags_dropped += DropAssumptionsOfReaders(root_readers, demanded_bits);
            }
            ++rewrites_this_run;

            // What this rewrite takes out of the function, for the rewrites
            // after it: an instruction of the tree goes once everything that
            // reads it has gone, starting with the root.
            if (options_.cost_model == MbaCostModel::kDyingInstructions && !for_readers) {
                retired.insert(cand.root);
                for (bool growing = true; growing;) {
                    growing = false;
                    for (const auto *ti : cand.tree) {
                        if (retired.contains(ti)) {
                            continue;
                        }
                        const bool unread = llvm::all_of(ti->users(), [&](const llvm::User *u) {
                            const auto *ui = llvm::dyn_cast< llvm::Instruction >(u);
                            return ui != nullptr && retired.contains(ui);
                        });
                        if (unread) {
                            retired.insert(ti);
                            growing = true;
                        }
                    }
                }
            }
            ++NumSimplified;
            if (outcome->accepted_unknown) {
                CountVerification([](VerificationCounters &counters) {
                    ++counters.rewrites_on_unknown;
                });
            }
            changed = true;

            // The replacement is itself an MBA tree the detector will find next
            // run, and re-solving it almost always just reproves that CoBRA's
            // own output cannot shrink further. Fingerprinting it now turns
            // that into a lookup; if a later pass reshapes it the recorded
            // shape stops matching and it is examined again.
            //
            // A replacement that is an instruction the function already held is
            // not CoBRA's output, and nothing has been learnt about it here.
            auto *new_inst = llvm::dyn_cast< llvm::Instruction >(new_val);
            // Nor is a leaf the rewrite came down to: it was never solved.
            //
            // And only a full collection's: the replacement's own collection
            // stops at the leaves the solve read only when those were where the
            // tree really ended. A cut, a boundary cut, a shared-value cut or a
            // collection stopped at `max_tree_nodes` has leaves inside the
            // expression, and the replacement's fingerprint would then describe
            // a larger tree - one nobody examined - and have it skipped.
            const bool whole_tree = cand.node_limit == 0 && !cand.boundary_cut
                && (options_.max_tree_nodes == 0 || cand.tree_size < options_.max_tree_nodes);
            if (whole_tree && new_inst != nullptr && !reuse.seen.contains(new_inst)
                && !llvm::is_contained(cand.leaf_values, new_val))
            {
                if (auto new_fp = ComputeMbaFingerprint(new_inst, options_.max_tree_nodes)) {
                    // The replacement has the root's readers, so its demand is
                    // the root's.
                    RecordMbaFingerprint(
                        new_inst, WithDemandedMask(*new_fp, cand.demanded_mask, cand.bitwidth),
                        options_tag
                    );
                }
            }

            LLVM_DEBUG(
                llvm::dbgs() << "CoBRA: simplified to "
                             << Render(*outcome->expr, real_vars, cand.bitwidth) << "\n"
            );

            // Last, because queuing moves `cand`: the roots that read what the
            // constant changed are collected again and queued, so this run
            // reaches what the constant makes of them. A root is found by
            // following the readers that stayed through the arithmetic that
            // reads them, to the first value something else reads too - a
            // store, a comparison, a call, an address - which is where a tree
            // ends. Found this way rather than among the queued candidates: a
            // root the detector declined when its tree was wider than
            // `max_vars` is often the one the constant brings back into reach.
            // The walk stops at the roots it finds, and after
            // `2 * max_tree_nodes` instructions in all.
            if (!constant_frontier.empty()) {
                const auto arithmetic = [](const llvm::Instruction *reader) {
                    return llvm::isa< llvm::BinaryOperator >(reader) || llvm::isa< llvm::CastInst >(reader)
                        || llvm::isa< llvm::SelectInst >(reader) || llvm::isa< llvm::FreezeInst >(reader);
                };
                const size_t budget = 2 * static_cast< size_t >(std::max< uint32_t >(options_.max_tree_nodes, 32));
                llvm::SmallSetVector< llvm::Instruction *, 8 > again;
                llvm::DenseSet< const llvm::Instruction * > walked;
                llvm::SmallVector< llvm::Instruction *, 32 > work(
                    constant_frontier.begin(), constant_frontier.end()
                );
                while (!work.empty() && walked.size() < budget) {
                    auto *at = work.pop_back_val();
                    if (!at->getType()->isIntegerTy() || replaced_roots.contains(at)
                        || !walked.insert(at).second)
                    {
                        continue;
                    }
                    const bool read_elsewhere = llvm::any_of(at->users(), [&](const llvm::User *user) {
                        const auto *reader = llvm::dyn_cast< llvm::Instruction >(user);
                        return reader == nullptr || !arithmetic(reader);
                    });
                    if (read_elsewhere) {
                        if (!requeued_roots.contains(at)
                            && (!to_inner_rewrite || inner_recollected[at] < 2))
                        {
                            again.insert(at);
                        }
                        continue;
                    }
                    for (llvm::User *user : at->users()) {
                        work.push_back(llvm::cast< llvm::Instruction >(user));
                    }
                }
                for (auto *root : again) {
                    if (auto fresh = collect_again(root)) {
                        if (DetectDebug()) {
                            llvm::errs() << "cobra: queued again over a constant it reads" << *root << "\n";
                        }
                        queue_key(*fresh);
                        candidates.push_back(std::move(*fresh));
                        origins.push_back(CandidateOrigin::kRecollected);
                        requeued_roots.insert(root);
                        if (to_inner_rewrite) {
                            ++inner_recollected[root];
                        }
                        ++stats.constant_roots_requeued;
                    }
                }
            }
        }

        // What the rewrites left without readers: the replaced roots, and
        // whatever only they read, transitively. Seeded from the roots rather
        // than swept over the whole function - which removed one level of a
        // dead chain per sweep, took dead code CoBRA had nothing to do with,
        // and judged deadness by `mayHaveSideEffects` alone, which an unread
        // `landingpad` passes - so only CoBRA's leftovers go, each once, by
        // LLVM's own rule for what may be deleted.
        if (changed) {
            // `RecursivelyDeleteTriviallyDeadInstructions` deletes what it is
            // given, readers or not - only an assertion checks - so a replaced
            // root something reads again is not given to it. None should be: a
            // candidate that would read one is stale (above). One that is all
            // the same is a defect to find, and is said; deleting it would leave
            // its reader reading a deleted value.
            llvm::SmallVector< llvm::WeakTrackingVH, 64 > dead;
            for (const llvm::Value *root : replaced_roots) {
                if (root->use_empty()) {
                    dead.emplace_back(const_cast< llvm::Value * >(root));
                    continue;
                }
                llvm::errs() << "CoBRA: a replaced root is read again, and is left in place: ";
                root->print(llvm::errs());
                llvm::errs() << "\n";
            }
            llvm::RecursivelyDeleteTriviallyDeadInstructions(dead);
        }

        // A `select` the rewrites left with one value on both arms is that value:
        // an arm proved equal to the other is answered with the instruction the
        // function already holds for it.
        for (auto &inst : llvm::make_early_inc_range(llvm::instructions(f))) {
            if (auto *select = llvm::dyn_cast< llvm::SelectInst >(&inst);
                select != nullptr && select->getTrueValue() == select->getFalseValue())
            {
                select->replaceAllUsesWith(select->getTrueValue());
                select->eraseFromParent();
                changed = true;
            }
        }

#ifdef COBRA_HAS_Z3
        // Over what the rewrites above left: a `select` whose arms agree on the
        // bits its readers read is either arm.
        if (ReadSelectsUnderTheirDemandedBits(f, fn_dominators, options_, options_tag, demanded_bits,
                                              stats.reader_flags_dropped)) {
            changed = true;
        }
        // Last: the comparisons that test a tree over one value for equality
        // in disguise. Every bit of the tested
        // value is taken as read - the demanded bits were taken before the
        // rewrites.
        if (ReadComparisonsAsEqualities(f, fn_dominators, options_, options_tag, {})) {
            changed = true;
        }
#endif

        if (speculation.Enabled()) {
            speculation.Drain(run_id, stats);
        }

        stats.nanoseconds = since(run_begin);
        MergeStatistics(stats);

        // Instructions are replaced and deleted, never blocks or edges.
        if (!changed) {
            return llvm::PreservedAnalyses::all();
        }
        llvm::PreservedAnalyses preserved;
        preserved.preserveSet< llvm::CFGAnalyses >();
        return preserved;
    }

    const char *NameOf(CandidateConsumer consumer) {
        switch (consumer) {
            case CandidateConsumer::kPointerOffset: return "pointer offset";
            case CandidateConsumer::kStoredValue:   return "stored value";
            case CandidateConsumer::kCompared:      return "compared";
            case CandidateConsumer::kCallArgument:  return "call argument";
            case CandidateConsumer::kReturned:      return "returned";
            case CandidateConsumer::kOther:         return "other";
            case CandidateConsumer::kUnused:        return "unused";
            case CandidateConsumer::kCount:         break;
        }
        return "?";
    }

    const char *NameOf(CandidateOrigin origin) {
        switch (origin) {
            case CandidateOrigin::kDetected:    return "detected in the function";
            case CandidateOrigin::kBoundaryCut: return "re-read at a bitwise boundary";
            case CandidateOrigin::kBooleanCut: return "re-read with narrow comparisons taken in";
            case CandidateOrigin::kSharedCut:   return "re-read over its shared values";
            case CandidateOrigin::kRecut:       return "the same root, cut shorter";
            case CandidateOrigin::kInnerRoot:   return "a root the tree buried";
            case CandidateOrigin::kSlice:       return "re-read at an extension's width";
            case CandidateOrigin::kSumGroup:
                return "one group of its sum, at an extension's width";
            case CandidateOrigin::kRecollected:
                return "collected again over a constant it reads";
            case CandidateOrigin::kCount:       break;
        }
        return "?";
    }

    void EnableStatistics(bool enabled) {
        auto &state = Stats();
        const std::lock_guard< std::mutex > lock(state.mutex);
        state.enabled = enabled;
    }

    bool StatisticsEnabled() {
        auto &state = Stats();
        const std::lock_guard< std::mutex > lock(state.mutex);
        return state.enabled;
    }

    UnknownMemo SaveUnknownMemo() {
        UnknownMemo memo;
        memo.outcomes   = SharedOutcomeCache().Unknowns();
        memo.background = SharedOutcomeCache().BackgroundUnknowns();
        for (auto &[key, result] : verify_detail::Cache().Unknowns()) {
            memo.verify.push_back({ std::move(key), result.timed_out });
        }
        // Sorted, so that two equal memos are equal however the tables are laid out.
        std::sort(memo.outcomes.begin(), memo.outcomes.end());
        std::sort(memo.background.begin(), memo.background.end());
        std::sort(memo.verify.begin(), memo.verify.end());
        return memo;
    }

    void RestoreUnknownMemo(const UnknownMemo &memo) {
        SharedOutcomeCache().RestoreUnknowns(memo.outcomes, memo.background);
        for (const auto &[key, timed_out] : memo.verify) {
            Z3VerifyResult result;
            result.unknown   = true;
            result.timed_out = timed_out;
            verify_detail::Cache().Insert(key, result);
        }
    }

    CobraStatistics Statistics() {
        auto &state = Stats();
        const std::lock_guard< std::mutex > lock(state.mutex);
        return state.totals;
    }

    void ResetStatistics() {
        auto &state = Stats();
        const std::lock_guard< std::mutex > lock(state.mutex);
        state.totals = CobraStatistics{};
    }

    VerificationCounters Verification() {
        auto &state = VerificationLedger();
        const std::lock_guard< std::mutex > lock(state.mutex);
        return state.counters;
    }

    void ResetVerification() {
        auto &state = VerificationLedger();
        const std::lock_guard< std::mutex > lock(state.mutex);
        state.counters = VerificationCounters{};
    }

    void PrintStatistics(llvm::raw_ostream &out) {
        const auto stats = Statistics();
        if (stats.runs == 0) {
            return;
        }
        const auto smt = SmtStrategyStatistics();

        const auto seconds = [](uint64_t nanoseconds) {
            return static_cast< double >(nanoseconds) / 1e9;
        };
        // A count with no time of its own: it is part of the line above it.
        const auto part = [&](const char *what, uint64_t count) {
            out << "  " << llvm::left_justify(what, 36) << llvm::format("%10llu\n", count);
        };
        const auto line = [&](const char *what, uint64_t count, uint64_t nanoseconds) {
            out << "  " << llvm::left_justify(what, 36) << llvm::format("%10llu", count)
                << llvm::format("%12.2f s\n", seconds(nanoseconds));
        };
        const auto cost = [&](const char *what, uint64_t nanoseconds) {
            out << "  " << llvm::left_justify(what, 36) << llvm::right_justify("", 10)
                << llvm::format("%12.2f s\n", seconds(nanoseconds));
        };
        const auto table = [&](const char *heading, const char *first,
                               const CandidateClass *rows, unsigned count,
                               const char *(*name)(unsigned)) {
            out << "  " << heading << ":\n";
            out << "    " << llvm::left_justify(first, 30)
                << llvm::right_justify("candidates", 12) << llvm::right_justify("solved", 9)
                << llvm::right_justify("time", 12) << '\n';
            for (unsigned index = 0; index < count; ++index) {
                if (rows[index].candidates == 0) {
                    continue;
                }
                out << "    " << llvm::left_justify(name(index), 30)
                    << llvm::format("%12llu", rows[index].candidates)
                    << llvm::format("%9llu", rows[index].solved)
                    << llvm::format("%10.2f s\n", seconds(rows[index].nanoseconds));
            }
        };

        const uint64_t looked_at = stats.detected + stats.requeued;
        out << "CoBRA statistics (cumulative):\n";
        line("runs", stats.runs, stats.nanoseconds);
        line("candidates looked at", looked_at,
             stats.solve_nanoseconds + stats.rebuild_nanoseconds);
        part("  detected in the function", stats.detected);
        part("  re-cut and descended into", stats.requeued);
        part("  roots already rewritten", stats.dead_roots);
        line("candidates solved", stats.solved, stats.solved_nanoseconds);
        part("  reading what the function held", stats.rewrites_reusing);
        part("    instructions read, not rebuilt", stats.reused_instructions);
        part("    over the budget had they been built", stats.rewrites_fit_by_reuse);
        line("candidates rejected",
             stats.rejected_unsolved + stats.rejected_cost + stats.rejected_budget
                 + stats.rejected_unverified + stats.rejected_cached,
             stats.rejected_nanoseconds);
        part("  no simplification found", stats.rejected_unsolved);
        part("  simplification not cheaper", stats.rejected_cost);
        part("  rebuilt IR over budget", stats.rejected_budget);
        part("  fits the budget, not verified", stats.rejected_unverified);
        part("  rejected by an earlier run", stats.rejected_cached);
        line("served from the outcome cache", stats.cache_hits, stats.cache_nanoseconds);
        cost("finding the candidates", stats.detect_nanoseconds);
        cost("  re-cutting and descending", stats.ladder_nanoseconds);
        cost("rebuilding the IR", stats.rebuild_nanoseconds);

        out << "  where the time goes (solved, not cached):\n";
        line("  searching for a rewrite", stats.search_found, stats.search_nanoseconds);
        cost("    of which the searches that found one", stats.search_found_nanoseconds);
        if (stats.leaf_identities != 0) {
            part("    a tree equal to one of its inputs (sweep)", stats.leaf_identities);
        }
        if (stats.boolean_trees != 0) {
            part("    trees read with their conditions as variables", stats.boolean_trees);
            part("      conditions read", stats.boolean_conditions);
            part("      pairs proved one condition", stats.boolean_merged);
            part("      pairs the solver could not decide", stats.boolean_undecided);
            part("      rewrites found", stats.boolean_found);
        }
        if (stats.free_leaf_trees != 0) {
            part("    trees read again with their masked leaves free", stats.free_leaf_trees);
            part("      rewrites found", stats.free_leaf_found);
        }
        if (stats.keyed_leaf_trees != 0) {
            part("    trees read again over the keyed values of their leaves", stats.keyed_leaf_trees);
            part("      rewrites found", stats.keyed_leaf_found);
        }
        if (stats.subterm_trees != 0) {
            part("    trees read as a bitwise function of their own subterms", stats.subterm_trees);
            part("      rewrites found", stats.subterm_found);
        }
        if (stats.affine_trees != 0) {
            part("    trees read as an affine function of their leaves", stats.affine_trees);
            part("      rewrites found", stats.affine_found);
        }
        cost("  proving by running every input", stats.enumeration_nanoseconds);
        line("  proving in a ring normal form (attempts)", stats.ring_attempted, stats.ring_nanoseconds);
        part("    proved without a solver", stats.ring_proved);
        part("  readers' poison flags dropped after a partial-bits rewrite", stats.reader_flags_dropped);
        part("  queued candidates whose root's readers grew", stats.demanded_grew);
        part("  queued candidates on an unreachable root", stats.unreachable_roots);
        part("  queued candidates reading a leaf the root does not see", stats.unavailable_leaves);
        part("  queued candidates over a root replaced this run", stats.stale_trees);
        part("    re-read in place over the constants it was replaced by", stats.constant_trees_reread);
        part("  readers of a constant replacement folded", stats.constant_readers_folded);
        part("  roots queued again over a constant they read", stats.constant_roots_requeued);
        part("  candidates without an expression to prove", stats.declined_no_expression);
        part("  worker tasks withdrawn for candidates passed by", stats.background_withdrawn_unneeded);
        part("  timeouts not recorded: the thread lacked the processor", stats.unknown_starved);
        {
            const auto phis = PhiArmStatistics();
            if (phis.checked != 0) {
                part("  transparent phi sets checked", phis.checked);
                part("    other arms the same computation", phis.exact_accept);
                part("    read as leaves: a leaf of the arm unavailable at the root", phis.leaf_unavailable);
            }
        }
        line("  proving with the solver", stats.solver_calls, stats.solver_nanoseconds);
        cost("    proved", stats.solver_proved_nanoseconds);
        cost("    refuted", stats.solver_refuted_nanoseconds);
        cost("    unknown", stats.solver_unknown_nanoseconds);
        part("    not re-asked, already unknown", stats.solver_unknown_skipped);
        part("  declined, stands on a loop-carried value", stats.declined_loop_carried);
        line("  found, then over the IR budget", stats.proved_over_budget,
             stats.proved_over_budget_nanoseconds);
        part("  cached rewrite over the IR budget", stats.cached_over_budget);
        line("  re-solved after a cache eviction", stats.resolved_after_eviction,
             stats.resolved_after_eviction_nanoseconds);
        line("  demanded bits (builds, queries)", stats.demanded_builds,
             stats.demanded_nanoseconds);
        part("    instructions settled from readers", stats.demanded_local_settled);
        part("    of which by a fixpoint over a cycle", stats.demanded_local_nodes);
        part("    cycles settled that way", stats.demanded_local_regions);
        part("    cycles too large, whole function", stats.demanded_local_declined);
        if (stats.demanded_check_compared != 0) {
            part("    checked against the whole function", stats.demanded_check_compared);
            part("      disagreements", stats.demanded_check_mismatches);
        }
        if (stats.background_submitted != 0) {
            out << "  solved ahead of the loop, on worker threads:\n";
            part("  candidates handed to the workers", stats.background_submitted);
            line("  solved by a worker (worker time)", stats.background_solved,
                 stats.background_nanoseconds);
            part("    left unproved, plainly over budget", stats.background_proofs_skipped);
            line("    proof ran out of budget, left to the loop", stats.background_unknown,
                 stats.background_unknown_nanoseconds);
            line("      the loop proved it again", stats.after_background_unknown_proved
                     + stats.after_background_unknown_refuted + stats.after_background_unknown_unknown,
                 stats.after_background_unknown_nanoseconds);
            part("        proved", stats.after_background_unknown_proved);
            part("        refuted", stats.after_background_unknown_refuted);
            part("        unknown again", stats.after_background_unknown_unknown);
            line("  answers the loop waited for", stats.background_settled,
                 stats.background_wait_nanoseconds);
            part("  withdrawn, solved by the loop", stats.background_withdrawn);
            cost("  waiting for workers at run end", stats.background_drain_nanoseconds);
        }
        if (smt.compiled + smt.folded + smt.fallbacks != 0) {
            out << "  proofs compiled through LLVM (smt-strategy):\n";
            part("  answered by the optimizer alone", smt.folded);
            part("    confirmed by the solver as built", smt.folded_confirmed);
            part("    left to the optimizer (solver out of time)", smt.folded_unconfirmed);
            part("  optimizer's 'equal' overturned by an independent check", smt.llvm_refuted);
            part("  optimized, then solved", smt.compiled);
            part("  not translatable, asked as built", smt.fallbacks);
            part("  race won by the compiled question", smt.race_compiled_won);
            part("  race won by the question as built", smt.race_direct_won);
            part("  race, neither answered", smt.race_both_unknown);
            if (smt.swept != 0) {
                part("  swept after the head start (smt-sweep)", smt.swept);
                part("    lemmas asked", smt.sweep_lemmas);
                part("    lemmas proved", smt.sweep_proved);
                part("      of which with shared subterms cut", smt.sweep_generalized);
                part("    candidates synthesized", smt.sweep_synthesized);
            }
        }
        cost("  ladder: boundary cuts", stats.boundary_nanoseconds);
        cost("  ladder: shared-value cuts", stats.shared_nanoseconds);
        cost("  ladder: re-cuts", stats.recut_nanoseconds);
        cost("  ladder: inner roots", stats.inner_nanoseconds);
        cost("  ladder: slices", stats.slice_nanoseconds);
        if (stats.slice_asked != 0) {
            out << "    slice claims asked " << stats.slice_asked << ", proved "
                << stats.slice_proved << ", refuted " << stats.slice_refuted << ", unknown "
                << stats.slice_unknown
                << " (a fitting rewrite dropped for it: " << stats.slice_claim_failed << ")\n";
        }
        cost("  ladder: sum groups", stats.sum_group_nanoseconds);
        if (stats.sum_group_roots != 0) {
            out << "    sums split " << stats.sum_group_split << " of " << stats.sum_group_roots
                << " asked, into " << stats.sum_group_groups
                << " group(s) read at an extension's width\n";
        }

        table("by where the candidate came from", "origin", stats.by_origin,
              static_cast< unsigned >(CandidateOrigin::kCount), [](unsigned index) {
                  return NameOf(static_cast< CandidateOrigin >(index));
              });

        uint64_t classified = 0;
        for (const auto &row : stats.by_consumer) {
            classified += row.candidates;
        }
        if (classified != 0) {
            table("by what reads the candidate", "consumer", stats.by_consumer,
                  static_cast< unsigned >(CandidateConsumer::kCount), [](unsigned index) {
                      return NameOf(static_cast< CandidateConsumer >(index));
                  });
            out << "    " << llvm::left_justify("reaching an address at all", 30)
                << llvm::format("%12llu", stats.reaching_pointer_offset)
                << llvm::format("%9llu", stats.solved_reaching_pointer_offset)
                << llvm::format("%10.2f s\n", seconds(stats.pointer_offset_nanoseconds));
        }

        out << "  by whether the tree stands on a loop-carried value:\n";
        for (unsigned index = 0; index < 2; ++index) {
            const auto &row = stats.by_loop_phi[index];
            if (row.candidates == 0) {
                continue;
            }
            out << "    "
                << llvm::left_justify(index == 1 ? "touches a loop-carried phi" : "does not", 30)
                << llvm::format("%12llu", row.candidates) << llvm::format("%9llu", row.solved)
                << llvm::format("%10.2f s\n", seconds(row.nanoseconds));
        }

        for (unsigned phi_row = 0; phi_row < 2; ++phi_row) {
            bool any = false;
            for (unsigned index = 0; index < static_cast< unsigned >(CandidateConsumer::kCount); ++index) {
                any |= stats.by_loop_phi_consumer[phi_row][index].candidates != 0;
            }
            if (!any) {
                continue;
            }
            out << (phi_row == 1 ? "    of those touching a loop-carried phi, by consumer:\n"
                                 : "    of those that do not, by consumer:\n");
            for (unsigned index = 0; index < static_cast< unsigned >(CandidateConsumer::kCount); ++index) {
                const auto &row = stats.by_loop_phi_consumer[phi_row][index];
                if (row.candidates == 0) {
                    continue;
                }
                out << "      "
                    << llvm::left_justify(NameOf(static_cast< CandidateConsumer >(index)), 28)
                    << llvm::format("%12llu", row.candidates) << llvm::format("%9llu", row.solved)
                    << llvm::format("%10.2f s\n", seconds(row.nanoseconds));
            }
            const auto &leaves = stats.by_loop_phi_constant_leaves[phi_row];
            if (leaves.candidates != 0) {
                out << "      " << llvm::left_justify("(every leaf a constant)", 28)
                    << llvm::format("%12llu", leaves.candidates) << llvm::format("%9llu", leaves.solved)
                    << llvm::format("%10.2f s\n", seconds(leaves.nanoseconds));
            }
        }

        out << "  by independent leaves:\n";
        for (unsigned index = 0; index <= CobraStatistics::kMaxVariableRow; ++index) {
            const auto &row = stats.by_variables[index];
            if (row.candidates == 0) {
                continue;
            }
            out << "    " << llvm::left_justify(std::to_string(index), 30)
                << llvm::format("%12llu", row.candidates) << llvm::format("%9llu", row.solved)
                << llvm::format("%10.2f s\n", seconds(row.nanoseconds));
        }
    }

} // namespace cobra

