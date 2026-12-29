#include "MBADetector.h"
#include "cobra/core/BitWidth.h"
#include "cobra/core/Expr.h"
#include "cobra/core/ExprTraversal.h"
#include "cobra/core/ExprUtils.h"
#include "cobra/core/Simplifier.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/PostOrderIterator.h"
#include "llvm/ADT/SmallBitVector.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/StringSet.h"
#include "llvm/ADT/bit.h"
#include "llvm/ADT/Statistic.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/DataLayout.h"
#include "llvm/IR/Module.h"
#include "llvm/Support/KnownBits.h"
#include "llvm/IR/CFG.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/InstrTypes.h"
#include "llvm/IR/Instruction.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/Intrinsics.h"
#include "llvm/IR/LLVMContext.h"
#include "llvm/IR/Metadata.h"
#include "llvm/IR/Type.h"
#include "llvm/Support/Casting.h"

#include <algorithm>
#include <atomic>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <map>
#include <memory>
#include <numeric>
#include <optional>
#include <cstdlib>
#include <queue>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#define DEBUG_TYPE "cobra"

STATISTIC(NumFingerprintSkips, "Number of MBA trees skipped (unchanged since last examined)");

namespace cobra {

    // `ptradd`: a byte `getelementptr` with one index.
    //
    // Its value is the pointer it walks from plus that index, so over the
    // indices alone it is an addition - and that is how the detector reads
    // it. The base is left out of the expression entirely, which keeps the
    // whole tree in integers and makes the rewrite a `getelementptr` again
    // rather than a cast: the value of `gep(base, simplified)` is `base +
    // simplified`, and `simplified` is what was proved equal to the sum of
    // the indices.
    //
    // Without this a chain cuts the sum it spells in half - `gep(gep(p, a),
    // b)` hides `a + b` - and any identity the obfuscator wrote across it is
    // invisible: no candidate is ever built for the sum, and the IR
    // afterwards cannot be told from one that was examined and left alone.
    //
    // The target computes addresses at the DataLayout's index width, and
    // truncates a wider index to it - which the sum of the indices at their
    // own width survives, reduction being a homomorphism. A narrower index is
    // sign-extended first, which the sum does not say, and such a
    // `getelementptr` is not read this way.
    const llvm::GetElementPtrInst *ByteGepOf(const llvm::Value *v) {
        const auto *gep = llvm::dyn_cast_or_null< llvm::GetElementPtrInst >(v);
        if (gep == nullptr || gep->getNumIndices() != 1
            || !gep->getSourceElementType()->isIntegerTy(8) || gep->getModule() == nullptr)
        {
            return nullptr;
        }
        const auto *index = gep->getOperand(1)->getType();
        if (!index->isIntegerTy() || index->getIntegerBitWidth() > 64
            || index->getIntegerBitWidth()
                < gep->getModule()->getDataLayout().getIndexTypeSizeInBits(gep->getType()))
        {
            return nullptr;
        }
        return gep;
    }

    // The pointer a chain of `ptradd`s walks from: what the rewrite adds the
    // simplified sum of the indices back to.
    llvm::Value *ByteGepBase(const llvm::GetElementPtrInst *gep) {
        const llvm::Value *base = gep->getPointerOperand();
        while (const auto *inner = ByteGepOf(base)) {
            base = inner->getPointerOperand();
        }
        return const_cast< llvm::Value * >(base);
    }

    const llvm::IntToPtrInst *ByteGepIntBase(const llvm::GetElementPtrInst *gep) {
        if (gep == nullptr || gep->getAddressSpace() != 0 || gep->getModule() == nullptr) {
            return nullptr;
        }
        const uint32_t addr_bits =
            gep->getModule()->getDataLayout().getIndexTypeSizeInBits(gep->getType());
        if (addr_bits == 0 || addr_bits > 64) {
            return nullptr;
        }
        const llvm::Value *step = gep;
        while (const auto *inner = ByteGepOf(step)) {
            if (inner->getAddressSpace() != 0
                || inner->getOperand(1)->getType()->getIntegerBitWidth() != addr_bits)
            {
                return nullptr;
            }
            step = inner->getPointerOperand();
        }
        const auto *itp = llvm::dyn_cast< llvm::IntToPtrInst >(step);
        if (itp == nullptr) {
            return nullptr;
        }
        const auto *src_ty = llvm::dyn_cast< llvm::IntegerType >(itp->getOperand(0)->getType());
        if (src_ty == nullptr || src_ty->getBitWidth() != addr_bits) {
            return nullptr;
        }
        return itp;
    }


    namespace {

        // The low 64 bits of a constant of any width: `getZExtValue` asserts
        // on a wider one, which a `trunc` of an i128 constant can bring into a
        // tree that is itself at most 64 bits wide.
        uint64_t LowWord(const llvm::ConstantInt *ci) {
            return ci->getValue().getBitWidth() <= 64 ? ci->getZExtValue()
                                                      : ci->getValue().trunc(64).getZExtValue();
        }

        // Metadata kind holding an MbaFingerprint plus the options tag it was
        // recorded under. Unknown metadata is dropped rather than rewritten
        // when a pass rebuilds an instruction, so a lost record only costs a
        // redundant examination — never a missed simplification.
        constexpr const char *kFingerprintMD = "cobra.mba";

        uint64_t MixFingerprint(uint64_t hash, uint64_t value) {
            constexpr uint64_t kGoldenRatio = 0x9E3779B97F4A7C15ULL;
            return hash ^ (value + kGoldenRatio + (hash << 6) + (hash >> 2));
        }

        // Hash and height of the subtree at `v`, memoized so a shared operand
        // is folded once no matter how many parents reach it.
        std::pair< uint64_t, uint32_t > FingerprintNode(
            llvm::Value *v, const llvm::DenseMap< llvm::Value *, uint32_t > &leaf_index,
            const llvm::DenseSet< llvm::Value * > &tree_set,
            const llvm::DenseMap< llvm::Value *, llvm::Value * > &phi_redirects,
            llvm::DenseMap< llvm::Value *, std::pair< uint64_t, uint32_t > > &memo,
            const std::vector< LeafBits > &leaf_bits
        ) {
            if (auto it = memo.find(v); it != memo.end()) {
                return it->second;
            }

            // Leaves are checked before the redirect map so that a phi kept as
            // a leaf hashes by position, matching how it is later evaluated.
            // What is known of the leaf's bits is part of the tree read, so it
            // is part of the identity - and a leaf nothing is known about
            // hashes as it always did.
            if (auto it = leaf_index.find(v); it != leaf_index.end()) {
                uint64_t hash = MixFingerprint(1, it->second);
                if (it->second < leaf_bits.size() && leaf_bits[it->second].Informative()) {
                    hash = MixFingerprint(hash, leaf_bits[it->second].zero);
                    hash = MixFingerprint(hash, leaf_bits[it->second].one);
                }
                const std::pair< uint64_t, uint32_t > leaf{ hash, 0 };
                memo[v] = leaf;
                return leaf;
            }
            if (auto *ci = llvm::dyn_cast< llvm::ConstantInt >(v)) {
                const std::pair< uint64_t, uint32_t > c{ MixFingerprint(2, LowWord(ci)),
                                                         0 };
                memo[v] = c;
                return c;
            }
            if (auto it = phi_redirects.find(v); it != phi_redirects.end()) {
                auto through =
                    FingerprintNode(it->second, leaf_index, tree_set, phi_redirects, memo, leaf_bits);
                // Read through only because every arm is the same computation
                // (`VerifyPhiArms`); how many arms there are is part of what
                // that was decided on.
                if (const auto *phi = llvm::dyn_cast< llvm::PHINode >(v)) {
                    through.first = MixFingerprint(through.first, 6 + phi->getNumIncomingValues());
                }
                memo[v] = through;
                return through;
            }

            auto *inst = llvm::dyn_cast< llvm::Instruction >(v);
            if (inst == nullptr || !tree_set.contains(v)) {
                // Anything the detector would not descend through is opaque;
                // its identity is irrelevant because it cannot be rewritten.
                const std::pair< uint64_t, uint32_t > opaque{ 3, 0 };
                memo[v] = opaque;
                return opaque;
            }

            // Guard against a cycle through an unverified phi by claiming the
            // slot before descending. A revisit then folds this placeholder,
            // which keeps the hash deterministic instead of recursing forever.
            memo[v] = { 4, 0 };

            // The operation, not just its opcode: two comparisons with
            // different predicates, two intrinsics behind one `call`, or two
            // casts from different widths compute different things, and a
            // verdict on one must not be read back for the other.
            uint64_t hash = MixFingerprint(5, inst->getOpcode());
            if (inst->getType()->isIntegerTy()) {
                hash = MixFingerprint(hash, inst->getType()->getIntegerBitWidth());
            }
            if (const auto *cmp = llvm::dyn_cast< llvm::CmpInst >(inst)) {
                hash = MixFingerprint(hash, cmp->getPredicate());
            }
            if (const auto *call = llvm::dyn_cast< llvm::CallBase >(inst)) {
                const auto *callee = call->getCalledFunction();
                hash               = MixFingerprint(
                    hash, callee != nullptr ? static_cast< uint64_t >(callee->getIntrinsicID()) + 1 : 0
                );
            }
            if (llvm::isa< llvm::CastInst >(inst) && inst->getOperand(0)->getType()->isIntegerTy()) {
                hash = MixFingerprint(hash, inst->getOperand(0)->getType()->getIntegerBitWidth());
            }
            uint32_t children = 0;
            for (llvm::Use &use : inst->operands()) {
                auto child =
                    FingerprintNode(use.get(), leaf_index, tree_set, phi_redirects, memo, leaf_bits);
                hash     = MixFingerprint(hash, child.first);
                children = std::max(children, child.second);
            }

            const std::pair< uint64_t, uint32_t > result{ hash, children + 1 };
            memo[v] = result;
            return result;
        }

        MbaFingerprint FingerprintTree(
            llvm::Instruction *root, const std::vector< llvm::Value * > &leaves,
            const llvm::DenseSet< llvm::Value * > &tree_set,
            const llvm::DenseMap< llvm::Value *, llvm::Value * > &phi_redirects,
            const std::vector< LeafBits > &leaf_bits = {}
        ) {
            llvm::DenseMap< llvm::Value *, uint32_t > leaf_index;
            for (uint32_t i = 0; i < leaves.size(); ++i) {
                leaf_index[leaves[i]] = i;
            }

            llvm::DenseMap< llvm::Value *, std::pair< uint64_t, uint32_t > > memo;
            auto walked = FingerprintNode(root, leaf_index, tree_set, phi_redirects, memo, leaf_bits);

            return MbaFingerprint{ .structure = walked.first,
                                   .depth     = walked.second,
                                   .num_vars  = static_cast< uint32_t >(leaves.size()) };
        }

        // True when `inst` already carries exactly this fingerprint under the
        // same options tag, meaning a previous run reached the same tree.
        bool FingerprintUnchanged(
            const llvm::Instruction &inst, const MbaFingerprint &fp, uint64_t options_tag
        ) {
            auto *node = inst.getMetadata(kFingerprintMD);
            if (node == nullptr || node->getNumOperands() != 4) {
                return false;
            }

            const auto read = [node](unsigned i) -> std::optional< uint64_t > {
                auto *as_const =
                    llvm::dyn_cast< llvm::ConstantAsMetadata >(node->getOperand(i));
                if (as_const == nullptr) {
                    return std::nullopt;
                }
                auto *as_int = llvm::dyn_cast< llvm::ConstantInt >(as_const->getValue());
                if (as_int == nullptr) {
                    return std::nullopt;
                }
                return as_int->getZExtValue();
            };

            auto structure = read(0);
            auto depth     = read(1);
            auto num_vars  = read(2);
            auto tag       = read(3);
            if (!structure || !depth || !num_vars || !tag) {
                return false;
            }

            return *structure == fp.structure && *depth == fp.depth && *num_vars == fp.num_vars
                && *tag == options_tag;
        }

        // Set by `NarrowRootsReadWide`.
        thread_local bool narrow_roots_read_wide = false;
        // Set by `SharedCutOfWideRoots`.
        thread_local bool shared_cut_of_wide_roots = false;
        // Set by `DominatingCutOfWideRoots`.
        thread_local bool dominating_cut_of_wide_roots = false;
        // Set by `HeldConstantProducts`: the metadata kind of a held product, or 0.
        thread_local unsigned held_product_kind = 0;

        // The internal values of `tree` that every path from `root` to `leaves`
        // passes through: returns up to three candidates in priority order —
        // (1) the shallowest dominator read more than once in `tree` (the tightest
        // reconvergent articulation cut), (2) the shallowest dominator that splits
        // into >= 2 distinct operands inside `tree`, and (3) the deepest dominator
        // nearest the leaves when distinct. A leaf unreachable over operand edges
        // (e.g. a phi redirect) yields empty.
        llvm::SmallVector< llvm::Instruction *, 3 > DominatingValues(
            llvm::Instruction *root, llvm::ArrayRef< llvm::Instruction * > tree,
            llvm::ArrayRef< llvm::Value * > leaves
        ) {
            llvm::SmallVector< llvm::Instruction *, 3 > result;
            if (leaves.empty()) {
                return result;
            }
            const llvm::DenseSet< const llvm::Value * > inside(tree.begin(), tree.end());
            const llvm::DenseSet< const llvm::Value * > ends(leaves.begin(), leaves.end());
            // Reverse post-order from the root over the tree's operand edges: every value
            // after each of its readers.
            std::vector< const llvm::Value * > post;
            llvm::DenseSet< const llvm::Value * > seen{ root };
            llvm::DenseMap< const llvm::Value *, std::vector< const llvm::Value * > > readers;
            std::vector< std::pair< const llvm::Instruction *, unsigned > > stack{ { root, 0 } };
            while (!stack.empty()) {
                auto &[node, next] = stack.back();
                if (next == node->getNumOperands()) {
                    post.push_back(node);
                    stack.pop_back();
                    continue;
                }
                const llvm::Value *operand = node->getOperand(next++);
                if (!inside.contains(operand) && !ends.contains(operand)) {
                    continue;
                }
                auto &list = readers[operand];
                if (list.empty() || list.back() != node) {
                    list.push_back(node);
                }
                if (!seen.insert(operand).second) {
                    continue;
                }
                if (const auto *inner = llvm::dyn_cast< llvm::Instruction >(operand);
                    inner != nullptr && inside.contains(operand))
                {
                    stack.emplace_back(inner, 0);
                } else {
                    post.push_back(operand);
                }
            }
            std::reverse(post.begin(), post.end());
            llvm::DenseMap< const llvm::Value *, int > number;
            for (size_t index = 0; index < post.size(); ++index) {
                number[post[index]] = static_cast< int >(index);
            }
            std::vector< int > dominator(post.size(), -1);
            dominator[0]           = 0;
            const auto intersect = [&](int a, int b) {
                while (a != b) {
                    while (a > b) {
                        a = dominator[static_cast< size_t >(a)];
                    }
                    while (b > a) {
                        b = dominator[static_cast< size_t >(b)];
                    }
                }
                return a;
            };
            for (size_t index = 1; index < post.size(); ++index) {
                int idom = -1;
                for (const auto *reader : readers.lookup(post[index])) {
                    const int at = number.lookup(reader);
                    idom         = idom < 0 ? at : intersect(idom, at);
                }
                dominator[index] = idom < 0 ? 0 : idom;
            }
            int common = -1;
            for (const auto *leaf : leaves) {
                const auto found = number.find(leaf);
                if (found == number.end()) {
                    return result;
                }
                const int idom = dominator[static_cast< size_t >(found->second)];
                common         = common < 0 ? idom : intersect(common, idom);
            }
            if (common <= 0) {
                return result;
            }
            llvm::Instruction *reconvergent = nullptr;
            llvm::Instruction *branching    = nullptr;
            for (int cur = common; cur > 0; cur = dominator[static_cast< size_t >(cur)]) {
                const auto *val = post[static_cast< size_t >(cur)];
                if (inside.contains(val) && val->getType()->isIntegerTy()) {
                    const auto *inst = llvm::cast< llvm::Instruction >(val);
                    if (readers.lookup(val).size() > 1) {
                        reconvergent = const_cast< llvm::Instruction * >(inst);
                    }
                    unsigned tree_ops           = 0;
                    const llvm::Value *first_op = nullptr;
                    for (const llvm::Value *op : inst->operands()) {
                        if (inside.contains(op) && op != first_op) {
                            first_op = op;
                            ++tree_ops;
                        }
                    }
                    if (tree_ops >= 2) {
                        branching = const_cast< llvm::Instruction * >(inst);
                    }
                }
            }
            llvm::Instruction *deepest = nullptr;
            if (const auto *cut = post[static_cast< size_t >(common)];
                inside.contains(cut) && cut->getType()->isIntegerTy())
            {
                deepest = const_cast< llvm::Instruction * >(llvm::cast< llvm::Instruction >(cut));
            }
            if (reconvergent != nullptr) {
                result.push_back(reconvergent);
            }
            if (branching != nullptr && branching != reconvergent) {
                result.push_back(branching);
            }
            if (deepest != nullptr && deepest != reconvergent && deepest != branching) {
                result.push_back(deepest);
            }
            return result;
        }
        // Set by `SharedValuesRead`.
        thread_local bool shared_values_read = false;
        // Set by `BitIntrinsicsRead`.
        thread_local bool bit_intrinsics_read = false;

        bool IsMbaOpcode(unsigned opcode) {
            switch (opcode) { // NOLINT(hicpp-multiway-paths-covered)
                case llvm::Instruction::Add:
                case llvm::Instruction::Sub:
                case llvm::Instruction::Mul:
                case llvm::Instruction::And:
                case llvm::Instruction::Or:
                case llvm::Instruction::Xor:
                case llvm::Instruction::Shl:
                case llvm::Instruction::LShr:
                case llvm::Instruction::AShr:
                case llvm::Instruction::ZExt:
                case llvm::Instruction::SExt:
                case llvm::Instruction::Trunc:
                case llvm::Instruction::Select:
                case llvm::Instruction::ICmp:
                    return true;
                default:
                    return false;
            }
        }

        // A funnel shift by a constant: what a rotate lifts to, and a bitwise
        // operator like any other once the amount is known -
        // `fshl(a, b, s) = (a << s) | (b >> (w - s))`. Left as a leaf it cuts
        // the value it rotates off from everything read through it, which is
        // where an obfuscator's identities over the same value then fail.
        const llvm::IntrinsicInst *FunnelShiftOf(const llvm::Value *v) {
            const auto *intrinsic = llvm::dyn_cast< llvm::IntrinsicInst >(v);
            if (intrinsic == nullptr
                || (intrinsic->getIntrinsicID() != llvm::Intrinsic::fshl
                    && intrinsic->getIntrinsicID() != llvm::Intrinsic::fshr)
                || !intrinsic->getType()->isIntegerTy()
                || !llvm::isa< llvm::ConstantInt >(intrinsic->getArgOperand(2)))
            {
                return nullptr;
            }
            return intrinsic;
        }

        // A byte swap: a fixed permutation of the value's bytes, which is a
        // bitwise operation like any other once the width is known -
        // `bswap(x) = OR_i (((x >> 8i) & 0xFF) << 8(n-1-i))`. Left as a leaf it
        // does what a funnel shift left as a leaf does: everything above it
        // reads an opaque variable in place of the value below, so an identity
        // an obfuscator wrote across it cannot be seen, and the value below
        // becomes a second variable standing for something the one above is a
        // function of.
        //
        // `bitreverse` is the same kind of permutation and is deliberately not
        // followed: it needs one term per *bit* rather than per byte, so the
        // tree it expands to is larger than anything the search could use.
        const llvm::IntrinsicInst *ByteSwapOf(const llvm::Value *v) {
            const auto *intrinsic = llvm::dyn_cast< llvm::IntrinsicInst >(v);
            if (intrinsic == nullptr || intrinsic->getIntrinsicID() != llvm::Intrinsic::bswap
                || !intrinsic->getType()->isIntegerTy())
            {
                return nullptr;
            }
            // The intrinsic is defined for a whole number of bytes, and two is
            // the smallest width that permutes anything.
            const auto width = intrinsic->getType()->getIntegerBitWidth();
            return width >= 16 && width % 8 == 0 ? intrinsic : nullptr;
        }

        // A bit reversal of an integer of at most 64 bits (`BitIntrinsicsRead`):
        // a flag word put together bit by bit, which InstCombine writes as a
        // reversal of a narrow value holding the bits to move. It reads its
        // operand bit by bit, one term per bit that can be set
        // (`PossibleBits`), so a reversal of a value with one bit to move is one
        // shift.
        //
        // A population count is the same kind of reading and is deliberately
        // not taken: it is a lifter's parity flag over a whole byte, eight
        // terms where the IR has one instruction, and over a replayed proof CFG
        // the rewrites that read it grew the function by more than they took
        // out of it.
        // True when every user of `inst` only inspects bit 0 (parity).
        bool IsParityOnlyUse(const llvm::Instruction *inst, unsigned depth = 0) {
            if (inst == nullptr || inst->use_empty() || depth > 3) {
                return false;
            }
            for (const llvm::User *u : inst->users()) {
                const auto *ui = llvm::dyn_cast< llvm::Instruction >(u);
                if (ui == nullptr) {
                    return false;
                }
                if (ui->getOpcode() == llvm::Instruction::Trunc && ui->getType()->isIntegerTy(1)) {
                    continue;
                }
                if (ui->getOpcode() == llvm::Instruction::And) {
                    if (const auto *ci = llvm::dyn_cast< llvm::ConstantInt >(ui->getOperand(1));
                        ci != nullptr && ci->getValue() == 1)
                    {
                        continue;
                    }
                    if (const auto *ci = llvm::dyn_cast< llvm::ConstantInt >(ui->getOperand(0));
                        ci != nullptr && ci->getValue() == 1)
                    {
                        continue;
                    }
                    return false;
                }
                if (ui->getOpcode() == llvm::Instruction::Xor) {
                    if ((llvm::isa< llvm::ConstantInt >(ui->getOperand(0))
                         || llvm::isa< llvm::ConstantInt >(ui->getOperand(1)))
                        && IsParityOnlyUse(ui, depth + 1))
                    {
                        continue;
                    }
                    return false;
                }
                if (ui->getOpcode() == llvm::Instruction::Shl) {
                    if (const auto *sh = llvm::dyn_cast< llvm::ConstantInt >(ui->getOperand(1));
                        sh != nullptr && sh->getBitWidth() <= 64 && sh->getZExtValue() < 64)
                    {
                        const uint64_t bit_mask = uint64_t{ 1 } << sh->getZExtValue();
                        const bool all_masked   = !ui->use_empty()
                            && llvm::all_of(ui->users(), [&](const llvm::User *su) {
                                   const auto *si = llvm::dyn_cast< llvm::BinaryOperator >(su);
                                   if (si == nullptr || si->getOpcode() != llvm::Instruction::And) {
                                       return false;
                                   }
                                   const auto *m = llvm::dyn_cast< llvm::ConstantInt >(si->getOperand(1));
                                   if (m == nullptr) {
                                       m = llvm::dyn_cast< llvm::ConstantInt >(si->getOperand(0));
                                   }
                                   return m != nullptr && m->getBitWidth() <= 64
                                       && (m->getZExtValue() & ~bit_mask) == 0;
                               });
                        if (all_masked) {
                            continue;
                        }
                    }
                    return false;
                }
                if (ui->getOpcode() == llvm::Instruction::ZExt && IsParityOnlyUse(ui, depth + 1)) {
                    continue;
                }
                return false;
            }
            return true;
        }

        // True when `v` is structurally guaranteed to be all-zeros or all-ones at its width
        // (e.g., `sext i1`, `ashr x, W-1`, or a `trunc` thereof), so `ctpop(v)` is `W * (v & 1)`.
        bool IsAllSameBits(const llvm::Value *v, unsigned depth = 0) {
            if (v == nullptr || depth > 4 || !v->getType()->isIntegerTy()) {
                return false;
            }
            const auto *inst = llvm::dyn_cast< llvm::Instruction >(v);
            if (inst == nullptr) {
                return false;
            }
            if (inst->getOpcode() == llvm::Instruction::SExt
                && inst->getOperand(0)->getType()->isIntegerTy(1))
            {
                return true;
            }
            if (inst->getOpcode() == llvm::Instruction::AShr) {
                if (const auto *sh = llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(1))) {
                    return sh->getZExtValue() == inst->getType()->getIntegerBitWidth() - 1;
                }
            }
            if (inst->getOpcode() == llvm::Instruction::Trunc) {
                return IsAllSameBits(inst->getOperand(0), depth + 1);
            }
            if (const auto *sel = llvm::dyn_cast< llvm::SelectInst >(inst)) {
                const auto *t = llvm::dyn_cast< llvm::ConstantInt >(sel->getTrueValue());
                const auto *f = llvm::dyn_cast< llvm::ConstantInt >(sel->getFalseValue());
                if (t != nullptr && f != nullptr) {
                    return (t->isZero() || t->isMinusOne()) && (f->isZero() || f->isMinusOne());
                }
            }
            return false;
        }

        // Safe, bounded `llvm.ctpop` reading (`BitIntrinsicsRead`):
        //  1. All-same-bit operand (`sext i1` / `trunc(ashr _, W-1)`): `ctpop(v) == W * (v & 1)` (1 term).
        //  2. Parity-only `ctpop.i8` (every user only inspects bit 0): exact GF(2) bit-XOR parity.
        // General unrestricted `ctpop` stays opaque so IR never bloats into 8-term sums.
        const llvm::IntrinsicInst *CtPopOf(const llvm::Value *v) {
            const auto *intrinsic = llvm::dyn_cast< llvm::IntrinsicInst >(v);
            if (!bit_intrinsics_read || intrinsic == nullptr
                || intrinsic->getIntrinsicID() != llvm::Intrinsic::ctpop
                || !intrinsic->getType()->isIntegerTy())
            {
                return nullptr;
            }
            const uint32_t width = intrinsic->getType()->getIntegerBitWidth();
            if (width < 2 || width > 64) {
                return nullptr;
            }
            if (IsAllSameBits(intrinsic->getArgOperand(0))) {
                return intrinsic;
            }
            if (width == 8 && IsParityOnlyUse(intrinsic)) {
                return intrinsic;
            }
            return nullptr;
        }

        const llvm::IntrinsicInst *BitReverseOf(const llvm::Value *v) {
            const auto *intrinsic = llvm::dyn_cast< llvm::IntrinsicInst >(v);
            if (!bit_intrinsics_read || intrinsic == nullptr
                || intrinsic->getIntrinsicID() != llvm::Intrinsic::bitreverse
                || !intrinsic->getType()->isIntegerTy() || intrinsic->getType()->getIntegerBitWidth() > 64)
            {
                return nullptr;
            }
            return intrinsic;
        }

        // The overflow bit (index 1) or the difference (index 0) of a signed
        // subtraction with overflow over integers of at most 64 bits
        // (`BitIntrinsicsRead`): the overflow flag of a comparison, which reads
        // `a`, `b` and nothing else.
        struct OverflowRead
        {
            const llvm::IntrinsicInst *op = nullptr;
            unsigned index                = 0;
        };

        std::optional< OverflowRead > OverflowOf(const llvm::Value *v) {
            const auto *extract = llvm::dyn_cast< llvm::ExtractValueInst >(v);
            if (!bit_intrinsics_read || extract == nullptr || extract->getNumIndices() != 1
                || extract->getIndices()[0] > 1)
            {
                return std::nullopt;
            }
            const auto *op = llvm::dyn_cast< llvm::IntrinsicInst >(extract->getAggregateOperand());
            if (op == nullptr || op->getIntrinsicID() != llvm::Intrinsic::ssub_with_overflow) {
                return std::nullopt;
            }
            const auto *type = llvm::dyn_cast< llvm::IntegerType >(op->getArgOperand(0)->getType());
            if (type == nullptr || type->getBitWidth() > 64 || type->getBitWidth() < 2) {
                return std::nullopt;
            }
            return OverflowRead{ op, extract->getIndices()[0] };
        }

        // The bits of `v` that can be set, at its own `width`: a model that
        // reads a value bit by bit need not read the ones LLVM knows are clear.
        // Exact on every value the program computes, which is what the model
        // is held to - the same reading the leaves' known bits are.
        uint64_t PossibleBits(const llvm::Value *v, uint32_t width) {
            uint64_t possible = Bitmask(width);
            if (const auto *constant = llvm::dyn_cast< llvm::ConstantInt >(v)) {
                return constant->getValue().getZExtValue() & possible;
            }
            const auto *inst = llvm::dyn_cast< llvm::Instruction >(v);
            if (inst != nullptr && inst->getModule() != nullptr && width <= 64) {
                const llvm::KnownBits known = llvm::computeKnownBits(v, inst->getModule()->getDataLayout());
                possible &= ~known.Zero.getZExtValue();
            }
            return possible;
        }

        // How many bytes a byte swap permutes.
        uint64_t ByteSwapBytes(const llvm::IntrinsicInst &bswap) {
            return bswap.getType()->getIntegerBitWidth() / 8;
        }

        // A two-operand minimum or maximum, which is the `select` over a
        // comparison it stands for. The model already writes a `select` in
        // existing operators (`B ^ ((A ^ B) & -c)`), so following one of these
        // costs nothing new; left as a leaf it cuts the two values it chooses
        // between off from everything read through it.
        const llvm::IntrinsicInst *MinMaxOf(const llvm::Value *v) {
            const auto *intrinsic = llvm::dyn_cast< llvm::IntrinsicInst >(v);
            if (intrinsic == nullptr || !intrinsic->getType()->isIntegerTy()) {
                return nullptr;
            }
            switch (intrinsic->getIntrinsicID()) { // NOLINT(hicpp-multiway-paths-covered)
                case llvm::Intrinsic::smax:
                case llvm::Intrinsic::smin:
                case llvm::Intrinsic::umax:
                case llvm::Intrinsic::umin:
                    return intrinsic;
                default:
                    return nullptr;
            }
        }

        // The comparison a minimum or maximum picks on: true when the *first*
        // operand is the one it returns.
        llvm::CmpInst::Predicate MinMaxPredicate(const llvm::IntrinsicInst &minmax) {
            switch (minmax.getIntrinsicID()) { // NOLINT(hicpp-multiway-paths-covered)
                case llvm::Intrinsic::smax:
                    return llvm::CmpInst::ICMP_SGT;
                case llvm::Intrinsic::smin:
                    return llvm::CmpInst::ICMP_SLT;
                case llvm::Intrinsic::umax:
                    return llvm::CmpInst::ICMP_UGT;
                default:
                    return llvm::CmpInst::ICMP_ULT;
            }
        }

        // An absolute value, which is the `select` over a sign test it stands for:
        // `abs(x) = x <s 0 ? 0 - x : x`, written in the operators a minimum or
        // maximum is. A protector spells a multiplication by a constant as the
        // product of the magnitude with the sign put back
        // (`x <s 0 ? -(abs(x) * k) : abs(x) * k`, which is `x * k`), and left as a
        // leaf the magnitude is a variable apart from the `x` the sign test
        // reads, so the identity cannot be seen. The minimum's `INT_MIN` is
        // `0 - INT_MIN`, which is what the operators compute; the form that makes
        // it poison is refined to that value, which a rewrite may do.
        const llvm::IntrinsicInst *AbsOf(const llvm::Value *v) {
            const auto *intrinsic = llvm::dyn_cast< llvm::IntrinsicInst >(v);
            if (intrinsic == nullptr || intrinsic->getIntrinsicID() != llvm::Intrinsic::abs
                || !intrinsic->getType()->isIntegerTy())
            {
                return nullptr;
            }
            return intrinsic;
        }

        // A saturating addition or subtraction, which is the wrapped result or
        // the bound it clamps to, chosen by its overflow test - a `select` over
        // a comparison, which the model already writes, as it does for a
        // minimum or maximum. A compiler spells a carry or an overflow flag
        // this way (`ssub.sat(a, b) == k` for "a - b is k and does not
        // overflow"), and left as a leaf the test becomes a variable of its
        // own, apart from the operands it reads: an identity that holds
        // because of what it tests - an obfuscator's `x == 0` correction,
        // say - cannot be seen.
        const llvm::IntrinsicInst *SaturatingOf(const llvm::Value *v) {
            const auto *intrinsic = llvm::dyn_cast< llvm::IntrinsicInst >(v);
            if (intrinsic == nullptr || !intrinsic->getType()->isIntegerTy()) {
                return nullptr;
            }
            switch (intrinsic->getIntrinsicID()) { // NOLINT(hicpp-multiway-paths-covered)
                case llvm::Intrinsic::uadd_sat:
                case llvm::Intrinsic::usub_sat:
                case llvm::Intrinsic::sadd_sat:
                case llvm::Intrinsic::ssub_sat:
                    return intrinsic;
                default:
                    return nullptr;
            }
        }

        // The rotate amount reduced to the type's width, and the width itself.
        std::pair< uint64_t, uint64_t > FunnelShiftAmount(const llvm::IntrinsicInst &fsh) {
            const uint64_t width = fsh.getType()->getIntegerBitWidth();
            const uint64_t amount =
                llvm::cast< llvm::ConstantInt >(fsh.getArgOperand(2))->getValue().urem(width);
            return { amount, width };
        }

        // A `freeze` over an integer, which is the identity on every value its
        // operand can actually take. Left as a leaf it does to a tree what a
        // funnel shift left as a leaf does: everything above it reads an opaque
        // variable in place of the value below, so an identity written across
        // it - and an obfuscator has no reason to avoid one - cannot be seen.
        // Worse, the value below becomes a *second* variable standing for an
        // expression the one above is a function of, so the tree claims an
        // independence the program does not have and no rewrite of it can hold.
        //
        // Following it costs nothing in the model: the evaluator and the AST
        // probe leaves over the whole width, so they already describe `freeze`
        // on a defined operand. What it costs in the IR is a guarantee, and
        // `CandidateNeedsFrozenLeaves` is where that is paid back.
        bool IsTransparentFreeze(const llvm::Value *v) {
            const auto *freeze = llvm::dyn_cast< llvm::FreezeInst >(v);
            // Only single-use freezes can be safely folded through: a multi-use freeze
            // correlates every reader to one concrete choice when its operand is poison,
            // and emitting a fresh freeze in a rewrite would split that correlation.
            return freeze != nullptr && freeze->getType()->isIntegerTy() && freeze->hasOneUse();
        }

        bool IsMbaInstruction(const llvm::Instruction *inst) {
            return IsMbaOpcode(inst->getOpcode()) || FunnelShiftOf(inst) != nullptr
                || BitReverseOf(inst) != nullptr || CtPopOf(inst) != nullptr
                || OverflowOf(inst).has_value()
                || ByteSwapOf(inst) != nullptr || MinMaxOf(inst) != nullptr || AbsOf(inst) != nullptr
                || SaturatingOf(inst) != nullptr || IsTransparentFreeze(inst)
                || ByteGepOf(inst) != nullptr;
        }

        // `icmp` produces i1, which is useless as a candidate root: it is only
        // worth following as the condition feeding a `select` in a wider tree.
        // A truncation is no better: the value it narrows is wider than the
        // root, so it could never join the tree, and the root would only ever
        // be rewritten into itself.
        bool IsMbaRootOpcode(unsigned opcode) {
            return opcode != llvm::Instruction::ICmp && opcode != llvm::Instruction::Trunc
                && IsMbaOpcode(opcode);
        }

        // A `ptradd` is a root only when it is a chain whose two halves are both
        // dynamic. One step is no sum at all - rooting there says nothing that
        // rooting at its index does not - and a shared base plus a constant
        // displacement is how a canonicalization spells one location: rewriting
        // that into a single step would collapse the one-pointer-per-location
        // form the alias analysis and the store coalescing are built on, for an
        // identity that is not there. An obfuscator's split is two computed
        // halves, and that is the shape worth rooting at.
        bool IsPtrAddChain(const llvm::Instruction *inst) {
            const auto *gep = ByteGepOf(inst);
            if (gep == nullptr) {
                return false;
            }
            if (const auto *itp = ByteGepIntBase(gep)) {
                // `gep(inttoptr(base_int), idx...)` computes `base_int + idx_0 + ...`:
                // root whenever at least two summands are dynamic (leaving single
                // constant-offset field accesses `gep(inttoptr(x), C)` untouched).
                unsigned dynamic = llvm::isa< llvm::ConstantInt >(itp->getOperand(0)) ? 0U : 1U;
                const llvm::Value *step = gep;
                while (const auto *g = ByteGepOf(step)) {
                    if (!llvm::isa< llvm::ConstantInt >(g->getOperand(1))) {
                        ++dynamic;
                    }
                    step = g->getPointerOperand();
                }
                return dynamic >= 2U;
            }
            const auto *inner = ByteGepOf(gep->getPointerOperand());
            return inner != nullptr && !llvm::isa< llvm::ConstantInt >(gep->getOperand(1))
                && !llvm::isa< llvm::ConstantInt >(inner->getOperand(1));
        }

        // A truncation of a wider integer to one of more than one bit: a reader
        // of the bits it keeps (`SharedValuesRead`). The wide value under it may
        // have readers that need every bit, and so a root of its own that cannot
        // drop a leaf the truncation never sees; the truncation, read at its own
        // width through the ring operations below it (`WideNodeFitsTreeWidth`),
        // is the root that can.
        bool IsNarrowReader(const llvm::Instruction *inst) {
            if (inst->getOpcode() != llvm::Instruction::Trunc) {
                return false;
            }
            const auto *from = llvm::dyn_cast< llvm::IntegerType >(inst->getOperand(0)->getType());
            const auto *to   = llvm::dyn_cast< llvm::IntegerType >(inst->getType());
            return from != nullptr && to != nullptr && from->getBitWidth() <= 64 && to->getBitWidth() > 1;
        }

        bool IsMbaRoot(const llvm::Instruction *inst) {
            return IsMbaRootOpcode(inst->getOpcode()) || FunnelShiftOf(inst) != nullptr
                || ByteSwapOf(inst) != nullptr || MinMaxOf(inst) != nullptr || AbsOf(inst) != nullptr
                || SaturatingOf(inst) != nullptr || IsPtrAddChain(inst)
                || (shared_values_read && IsNarrowReader(inst));
        }

        // The operators that read their operands bit by bit, and the ones that
        // carry between bits. An arithmetic value under a bitwise reader can
        // only ever be a variable to the reading above it - no sum of atoms
        // over `a` and `b` equals `(a + b) ^ c` - which is what the boundary
        // cut in `CollectTree` is about.
        bool IsArithmeticOpcode(unsigned opcode) {
            return opcode == llvm::Instruction::Add || opcode == llvm::Instruction::Sub
                || opcode == llvm::Instruction::Mul || opcode == llvm::Instruction::Shl;
        }

        bool IsBitwiseReaderOpcode(unsigned opcode) {
            switch (opcode) { // NOLINT(hicpp-multiway-paths-covered)
                case llvm::Instruction::And:
                case llvm::Instruction::Or:
                case llvm::Instruction::Xor:
                case llvm::Instruction::LShr:
                case llvm::Instruction::AShr:
                case llvm::Instruction::Trunc:
                case llvm::Instruction::ZExt:
                case llvm::Instruction::SExt:
                    return true;
                default:
                    return false;
            }
        }

        // The width of `v` when it is an integer narrower than the tree, else
        // zero. Such a value is held zero-extended and masked back to its own
        // width wherever an operation could carry into the bits above it.
        uint32_t NarrowWidth(const llvm::Value *v, uint32_t bw) {
            const auto *ty = v->getType();
            if (!ty->isIntegerTy() || ty->getIntegerBitWidth() >= bw) {
                return 0;
            }
            return ty->getIntegerBitWidth();
        }

        // Predicates the evaluator can reproduce from a value masked to the
        // tree width. Ordered comparisons are normalised to lt/le by swapping
        // operands, so gt/ge need no separate handling.
        bool IsSupportedPredicate(llvm::CmpInst::Predicate pred) {
            switch (pred) { // NOLINT(hicpp-multiway-paths-covered)
                case llvm::CmpInst::ICMP_EQ:
                case llvm::CmpInst::ICMP_NE:
                case llvm::CmpInst::ICMP_ULT:
                case llvm::CmpInst::ICMP_ULE:
                case llvm::CmpInst::ICMP_UGT:
                case llvm::CmpInst::ICMP_UGE:
                case llvm::CmpInst::ICMP_SLT:
                case llvm::CmpInst::ICMP_SLE:
                case llvm::CmpInst::ICMP_SGT:
                case llvm::CmpInst::ICMP_SGE:
                    return true;
                default:
                    return false;
            }
        }

        bool IsTreeWidthInt(const llvm::Value *v, uint32_t bw) {
            auto *ty = v->getType();
            return ty->isIntegerTy() && ty->getIntegerBitWidth() == bw;
        }

        // A comparison that is the top of its own tree
        // (`CobraPassOptions::read_conditions`): nothing wider reads it, so no
        // root covers the arithmetic it compares unless it is one itself. It is
        // rooted at the width of its operands, where its value is the 0 or 1 it
        // yields, as a comparison inside a tree already is.
        //
        // A reader that is another comparison, a `select` or any integer value
        // is a tree of its own and reads this one as part of it, which is the
        // better root: the condition is taken only when every reader is a
        // terminator. A `select` is left out for that reason and not for want of
        // a reading.
        const llvm::ICmpInst *ConditionRootOf(const llvm::Instruction *inst) {
            const auto *cmp = llvm::dyn_cast< llvm::ICmpInst >(inst);
            if (cmp == nullptr || !IsSupportedPredicate(cmp->getPredicate())) {
                return nullptr;
            }
            auto *operand = cmp->getOperand(0)->getType();
            if (!operand->isIntegerTy() || operand->getIntegerBitWidth() > 64
                || operand->getIntegerBitWidth() == 0)
            {
                return nullptr;
            }
            if (cmp->use_empty()) {
                return nullptr;
            }
            // With `SharedValuesRead`, a terminator among the readers is enough:
            // the trees of the others read the comparison, and the branch reads
            // nothing they rewrite.
            if (shared_values_read) {
                return llvm::any_of(cmp->users(), [](const llvm::User *user) {
                    const auto *reader = llvm::dyn_cast< llvm::Instruction >(user);
                    return reader != nullptr && reader->isTerminator();
                }) ? cmp : nullptr;
            }
            for (const llvm::User *user : cmp->users()) {
                const auto *reader = llvm::dyn_cast< llvm::Instruction >(user);
                if (reader == nullptr || !reader->isTerminator()) {
                    return nullptr;
                }
            }
            return cmp;
        }

        // A value wider than the tree normally has no reading at the tree's
        // width and stays a leaf. A logical shift by a constant is the one
        // exception worth making.
        //
        // When every reader of the shift truncates its result, the shift is
        // only ever read for the bits it brought down; and when the highest of
        // those started below the tree's width, they all came from the low `bw`
        // bits of the value being shifted - which is exactly what the tree
        // holds for a wider value. Shifting those gives the same bits, and the
        // truncation above discards the positions the narrow shift filled with
        // zeros instead of the bits it could not reach.
        //
        // This is what lets a word taken apart into slices and put back
        // together be read as one expression over one variable. Without it each
        // slice is an opaque leaf of its own, so the halves of a value look
        // independent and no identity spanning them can be found - which is how
        // `(sext x ^ C)` split into two halves, each xored with a constant and
        // recombined, stays thirteen instructions when it is `x + 1`.
        bool WideSliceFitsTreeWidth(const llvm::Instruction *inst, uint32_t bw) {
            if (inst->getOpcode() != llvm::Instruction::LShr || inst->use_empty()) {
                return false;
            }
            const auto *amount = llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(1));
            if (amount == nullptr || amount->getValue().uge(bw)) {
                return false;
            }
            const uint32_t shift = static_cast< uint32_t >(amount->getZExtValue());
            for (const llvm::User *user : inst->users()) {
                const auto *trunc = llvm::dyn_cast< llvm::TruncInst >(user);
                if (trunc != nullptr) {
                    if (shift + trunc->getType()->getIntegerBitWidth() > bw) {
                        return false;
                    }
                    continue;
                }
                // What else reads the shift is wrong about it only inside a tree
                // read at `bw`, which holds the low bits alone. A comparison of
                // the whole word is a leaf of any such tree (`FitsTreeWidth`),
                // and a store, a return or a call that is no operator of the
                // model is in none: each reads the shift outside every reading
                // that holds it narrow (`SharedValuesRead`).
                const auto *reader = llvm::dyn_cast< llvm::Instruction >(user);
                const bool outside = reader != nullptr
                    && (llvm::isa< llvm::ICmpInst >(reader) || llvm::isa< llvm::StoreInst >(reader)
                        || llvm::isa< llvm::ReturnInst >(reader)
                        || (llvm::isa< llvm::CallBase >(reader) && !IsMbaInstruction(reader)));
                if (!shared_values_read || !outside) {
                    return false;
                }
            }
            return true;
        }

        // The bit a sign extension copies, as a mask over the tree width, or
        // zero when the extension is not modelled as the ring expression
        // `(v ^ 2^(n-1)) - 2^(n-1)` - because it is not a sign extension, or
        // because the node is wider than the tree and so reads through (see
        // `FitsTreeWidth` and `WideNodeFitsTreeWidth`).
        //
        // One answer for the three readings of a tree - the collection's width
        // check, the probe plan and the Expr - so none of them can model the
        // extension differently from the others.
        uint64_t SignBitOfExtensionSource(const llvm::Instruction *inst, uint32_t bw) {
            if (inst->getOpcode() != llvm::Instruction::SExt || !inst->getType()->isIntegerTy()
                || inst->getType()->getIntegerBitWidth() > bw)
            {
                return 0;
            }
            const auto *source = inst->getOperand(0)->getType();
            if (!source->isIntegerTy() || source->getIntegerBitWidth() >= bw) {
                return 0;
            }
            return uint64_t{ 1 } << (source->getIntegerBitWidth() - 1);
        }

        // The bit the sign lands on when an arithmetic right shift is read as
        // the ring expression `(lshr(v, c) ^ H) - H`, as a mask over the
        // shifted value's own width - or zero when the shift is not modelled
        // that way and stays a leaf.
        //
        // `ashr(v, c)` on a value of `w` bits held zero-extended is the logical
        // shift with the sign copied into the `c` bits it vacated, and
        // `H = 2^(w-1-c)` is where that sign bit lands: flipping it adds or
        // subtracts `H`, and subtracting it back leaves the value where the bit
        // was clear and the value with every higher bit set where it was set.
        // The same identity a sign extension is read by
        // (`SignBitOfExtensionSource`), one shift further down, and exact at
        // any width in the operators the model already has.
        //
        // Left as a leaf, an `ashr` cuts the value it shifts off from every
        // other reading of that value, which is the whole of an identity the
        // obfuscator writes across it: `zext(x ^ m) ^ sext(m)` is `sext x` only
        // when `m` is `ashr(x, 31)`, and with the shift a leaf `m` and `x` are
        // two independent variables and the identity is not there to find.
        //
        // Zero for a variable amount, which has no expression at all; for an
        // amount at or past the value's own width, which is poison; and for a
        // value wider than the tree, whose sign bit is not in the tree to begin
        // with.
        //
        // One answer for the three readings of a tree, for the reason
        // `SignBitOfExtensionSource` gives.
        uint64_t AShrSignBit(const llvm::Instruction *inst, uint32_t bw) {
            if (inst->getOpcode() != llvm::Instruction::AShr
                || !inst->getType()->isIntegerTy())
            {
                return 0;
            }
            const uint32_t width = inst->getType()->getIntegerBitWidth();
            if (width == 0 || width > bw) {
                return 0;
            }
            const auto *amount = llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(1));
            if (amount == nullptr || amount->getValue().uge(width)) {
                return 0;
            }
            return uint64_t{ 1 } << (width - 1 - amount->getZExtValue());
        }

        // Whether a node wider than the tree has an exact reading at the tree's
        // width `bw`, which is its low `bw` bits.
        //
        // The descent only ever arrives at such a node from a reader that looks
        // at nothing else: a truncation to `bw` bits or fewer, the slice above,
        // or - by induction - another node admitted here. So the question is
        // whether the node's own low `bw` bits are a function of its operands'
        // low `bw` bits, and for the ring operations they are: reduction modulo
        // `2^bw` is a homomorphism, which is the same fact that lets a narrower
        // node be held zero-extended and masked. The bitwise operators work bit
        // by bit; a left shift by a constant is a multiplication; extending a
        // value leaves its low bits where they were, as long as a sign extension
        // starts at or above `bw` - from below it the copied sign bit lands
        // inside the tree, and the model has no reading for that. A right shift
        // moves bits down from above, so it is exact only as the slice; division
        // and comparison read the whole word and stay leaves.
        //
        // Without this the tree stops at the first wide value it meets, and what
        // it rewrites is phrased over `trunc` of that value. An obfuscator widens
        // `x` before taking it apart - `sext x ^ C` - and parks the wide value in
        // a slot as well, so nothing downstream can sink the truncation through
        // a `xor` with other readers, and `x + 1` is left as
        // `(trunc (sext x ^ C) ^ K) + 1`.
        bool WideNodeFitsTreeWidth(const llvm::Instruction *inst, uint32_t bw) {
            if (WideSliceFitsTreeWidth(inst, bw)) {
                return true;
            }
            // Constants are read through `getZExtValue`.
            if (inst->getType()->getIntegerBitWidth() > 64) {
                return false;
            }
            switch (inst->getOpcode()) {
                case llvm::Instruction::Add:
                case llvm::Instruction::Sub:
                case llvm::Instruction::Mul:
                case llvm::Instruction::And:
                case llvm::Instruction::Or:
                case llvm::Instruction::Xor:
                    return true;
                case llvm::Instruction::Shl: {
                    const auto *amount = llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(1));
                    return amount != nullptr && amount->getValue().ult(bw);
                }
                case llvm::Instruction::ZExt:
                    return inst->getOperand(0)->getType()->isIntegerTy();
                case llvm::Instruction::SExt: {
                    const auto *src = inst->getOperand(0)->getType();
                    return src->isIntegerTy() && src->getIntegerBitWidth() >= bw;
                }
                default:
                    return false;
            }
        }

        // Every slot in a tree is evaluated under one mask, so a comparison of
        // operands narrower than the root would order them by a sign bit they
        // do not have. An `icmp` therefore only joins the tree when it compares
        // at the tree width; otherwise it stays a leaf, the behaviour that
        // predates its support.
        //
        // A `select` needs its condition to come from such an `icmp` or an i1
        // constant. Any other condition would enter the tree as an i1 leaf, and
        // leaves are probed across the full width, so it would be fed values a
        // one-bit value can never take. Its arms may be narrower than the tree:
        // it hands one of them on untouched, and a narrow value is held in range
        // like any other (see below), so the value chosen is in range as well -
        // a carry picked by a comparison of the whole word and merged into a
        // half of it is the shape this is for. One wider than the tree is left
        // to `WideNodeFitsTreeWidth`, which does not take it.
        //
        // A collection with narrow comparisons taken in (`NarrowReading`) also
        // takes a comparison of narrower operands, in a `select` condition as
        // well. Held zero-extended, two values are equal, and ordered without
        // regard to sign, exactly as they are at their own width: the boolean
        // cut (`BooleanCutMbaCandidate`) takes those. A signed predicate reads
        // the operands' own top bit, which is not the tree's; the exact reading
        // (`ExactNarrowReadingMbaCandidate`) takes it too, as the same signed
        // comparison of the operands' sign extensions to the tree width
        // (`NarrowSignBit`), which keep the signed order - the
        // `(v ^ 2^(n-1)) - 2^(n-1)` a `sext` is read as.
        bool ComparesExactlyNarrow(const llvm::ICmpInst &cmp, uint32_t bw, NarrowReading narrow) {
            const auto *ty = cmp.getOperand(0)->getType();
            if (narrow == NarrowReading::kNone || !ty->isIntegerTy() || ty->getIntegerBitWidth() > bw) {
                return false;
            }
            return cmp.isEquality() || cmp.isUnsigned() || (narrow == NarrowReading::kSigned && cmp.isSigned());
        }

        // The operands' own sign bit, `2^(n-1)`, of a signed comparison of `n`-bit
        // values in a wider tree (`ComparesExactlyNarrow`): each operand, held
        // zero-extended, is read as its sign extension `(v ^ 2^(n-1)) - 2^(n-1)`
        // and the comparison is made at the tree width, where sign extension
        // keeps the signed order. Zero for a comparison at the tree width, or
        // one that is not signed.
        //
        // One answer for the readings of a tree - the probe plan and the Expr -
        // as `SignBitOfExtensionSource` is.
        uint64_t NarrowSignBit(const llvm::ICmpInst &cmp, uint32_t bw) {
            const auto *ty = cmp.getOperand(0)->getType();
            if (!cmp.isSigned() || !ty->isIntegerTy() || ty->getIntegerBitWidth() >= bw) {
                return 0;
            }
            return uint64_t{ 1 } << (ty->getIntegerBitWidth() - 1);
        }

        // True when `v` is structurally guaranteed to evaluate strictly inside `{0, 1}`
        // on every input (matching both `TreeEvalPlan` probes and `Expr`).
        bool IsSyntacticallyZeroOrOne(const llvm::Value *v, unsigned depth = 0) {
            if (v == nullptr || depth > 4 || !v->getType()->isIntegerTy()) {
                return false;
            }
            if (v->getType()->isIntegerTy(1)) {
                return true;
            }
            if (const auto *ci = llvm::dyn_cast< llvm::ConstantInt >(v)) {
                return ci->isZero() || ci->isOne();
            }
            const auto *inst = llvm::dyn_cast< llvm::Instruction >(v);
            if (inst == nullptr) {
                return false;
            }
            if (inst->getOpcode() == llvm::Instruction::ZExt
                && inst->getOperand(0)->getType()->isIntegerTy(1))
            {
                return true;
            }
            if (inst->getOpcode() == llvm::Instruction::And) {
                if (const auto *ci = llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(1));
                    ci != nullptr && ci->isOne())
                {
                    return true;
                }
                if (const auto *ci = llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(0));
                    ci != nullptr && ci->isOne())
                {
                    return true;
                }
            }
            if (inst->getOpcode() == llvm::Instruction::LShr) {
                if (const auto *sh = llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(1));
                    sh != nullptr && sh->getBitWidth() <= 64
                    && sh->getZExtValue() + 1 == inst->getType()->getIntegerBitWidth())
                {
                    return true;
                }
            }
            if (inst->getOpcode() == llvm::Instruction::Xor
                || inst->getOpcode() == llvm::Instruction::Or)
            {
                return IsSyntacticallyZeroOrOne(inst->getOperand(0), depth + 1)
                    && IsSyntacticallyZeroOrOne(inst->getOperand(1), depth + 1);
            }
            if (const auto *sel = llvm::dyn_cast< llvm::SelectInst >(inst)) {
                return IsSyntacticallyZeroOrOne(sel->getTrueValue(), depth + 1)
                    && IsSyntacticallyZeroOrOne(sel->getFalseValue(), depth + 1);
            }
            return false;
        }

        // True when `cond` is a pure 1-bit test whose leaves are strictly `trunc iN -> i1`,
        // narrow/full-width single-bit / sign-bit `icmp`s, or `i1` constants, guaranteeing
        // every probe evaluates `cond` strictly inside `{0, 1}` with zero opaque `i1` leaves.
        bool IsBitTestICmp(const llvm::ICmpInst &cmp, uint32_t bw, NarrowReading narrow) {
            const auto *opTy = cmp.getOperand(0)->getType();
            if (!opTy->isIntegerTy()) {
                return false;
            }
            const uint32_t w = opTy->getIntegerBitWidth();
            if (w < 2 || w > bw) {
                return false;
            }
            if (w < bw && narrow == NarrowReading::kNone) {
                return false;
            }
            const auto pred = cmp.getPredicate();
            if ((pred == llvm::CmpInst::ICMP_EQ || pred == llvm::CmpInst::ICMP_NE)
                && IsSyntacticallyZeroOrOne(cmp.getOperand(0))
                && IsSyntacticallyZeroOrOne(cmp.getOperand(1)))
            {
                return true;
            }
            const auto *rhs = llvm::dyn_cast< llvm::ConstantInt >(cmp.getOperand(1));
            if (rhs == nullptr) {
                return false;
            }
            if ((pred == llvm::CmpInst::ICMP_SLT && rhs->isZero())
                || (pred == llvm::CmpInst::ICMP_SGT && rhs->isMinusOne()))
            {
                return true;
            }
            if (pred == llvm::CmpInst::ICMP_EQ || pred == llvm::CmpInst::ICMP_NE) {
                if (const auto *andOp = llvm::dyn_cast< llvm::BinaryOperator >(cmp.getOperand(0));
                    andOp != nullptr && andOp->getOpcode() == llvm::Instruction::And)
                {
                    if (const auto *m = llvm::dyn_cast< llvm::ConstantInt >(andOp->getOperand(1));
                        m != nullptr && m->getValue().isPowerOf2()
                        && (rhs->isZero() || rhs->getValue() == m->getValue()))
                    {
                        return true;
                    }
                }
            }
            return false;
        }

        bool IsBitTestSelectCondition(
            const llvm::Value *cond, uint32_t bw, NarrowReading narrow, unsigned depth = 0
        ) {
            if (cond == nullptr || !cond->getType()->isIntegerTy(1) || depth > 4) {
                return false;
            }
            if (llvm::isa< llvm::ConstantInt >(cond)) {
                return true;
            }
            if (const auto *trunc = llvm::dyn_cast< llvm::TruncInst >(cond)) {
                const auto *srcTy = trunc->getOperand(0)->getType();
                return srcTy->isIntegerTy() && srcTy->getIntegerBitWidth() <= 64;
            }
            if (const auto *cmp = llvm::dyn_cast< llvm::ICmpInst >(cond)) {
                return ComparesExactlyNarrow(*cmp, bw, narrow) || IsBitTestICmp(*cmp, bw, narrow)
                    || (IsTreeWidthInt(cmp->getOperand(0), bw)
                        && IsSupportedPredicate(cmp->getPredicate()));
            }
            if (const auto *bin = llvm::dyn_cast< llvm::BinaryOperator >(cond)) {
                const unsigned op = bin->getOpcode();
                if (op == llvm::Instruction::And || op == llvm::Instruction::Or
                    || op == llvm::Instruction::Xor)
                {
                    return IsBitTestSelectCondition(bin->getOperand(0), bw, narrow, depth + 1)
                        && IsBitTestSelectCondition(bin->getOperand(1), bw, narrow, depth + 1);
                }
            }
            return false;
        }

        bool FitsTreeWidth(
            const llvm::Instruction *inst, uint32_t bw, NarrowReading narrow_comparisons = NarrowReading::kNone
        ) {
            if (const auto *gep = ByteGepOf(inst)) {
                return bw == gep->getOperand(1)->getType()->getIntegerBitWidth();
            }
            if (const auto *cmp = llvm::dyn_cast< llvm::ICmpInst >(inst)) {
                if (ComparesExactlyNarrow(*cmp, bw, narrow_comparisons)
                    || IsBitTestICmp(*cmp, bw, narrow_comparisons))
                {
                    return true;
                }
                return IsTreeWidthInt(cmp->getOperand(0), bw)
                    && IsSupportedPredicate(cmp->getPredicate());
            }

            // A byte swap is exact at the value's own width, which the lowering
            // masks its operand to; wider than the tree it stays a leaf.
            if (const auto *bswap = ByteSwapOf(inst)) {
                return bswap->getType()->getIntegerBitWidth() <= bw;
            }

            // So are a reversal of bits and the overflow of a subtraction of
            // values held at their own width: each reads the bits of its
            // operands below that width alone.
            if (const auto *reverse = BitReverseOf(inst)) {
                return reverse->getType()->getIntegerBitWidth() <= bw;
            }
            if (const auto *ctpop = CtPopOf(inst)) {
                return ctpop->getType()->getIntegerBitWidth() <= bw;
            }
            if (const auto overflow = OverflowOf(inst)) {
                return overflow->op->getArgOperand(0)->getType()->getIntegerBitWidth() <= bw;
            }

            // A minimum or maximum compares whole words, so it is only exact at
            // the width the tree is evaluated at: a narrower value is held
            // zero-extended inside the tree, and a signed comparison of the
            // extended words is not the one the program made.
            if (const auto *minmax = MinMaxOf(inst)) {
                return minmax->getType()->getIntegerBitWidth() == bw;
            }

            // An absolute value tests the sign bit of its own width: exact at the
            // width the tree is evaluated at, as a minimum or maximum is.
            if (const auto *abs = AbsOf(inst)) {
                return abs->getType()->getIntegerBitWidth() == bw;
            }

            // A saturating operation overflows at its own width, and a signed
            // one reads the sign bit there: exact at the width the tree is
            // evaluated at, and only there, as a minimum or maximum is.
            if (const auto *saturating = SaturatingOf(inst)) {
                return saturating->getType()->getIntegerBitWidth() == bw;
            }

            // A `select` is read with its condition, which takes any `i1`
            // condition the tree reads: a constant, a comparison at the tree's
            // width (or, on the boolean cut, a narrower one it reads exactly),
            // a bit-test (`trunc iN -> i1`), or a 1-bit Boolean combination
            // (`and`/`or`/`xor`) of those — for both constant and general arms.
            if (inst->getOpcode() == llvm::Instruction::Select) {
                if (!inst->getType()->isIntegerTy() || inst->getType()->getIntegerBitWidth() > bw) {
                    return false;
                }
                const llvm::Value *cond = inst->getOperand(0);
                if (IsBitTestSelectCondition(cond, bw, narrow_comparisons)) {
                    return true;
                }
                // Constant-arm selects over external or narrow `i1` leaves are
                // poison-free, bounded, and masked to `{0, 1}` by both `TreeEvalPlan`
                // and `BuildExprFromIRImpl`. Dynamic-arm selects stay out so we never
                // pull arbitrary branch arms (and freeze requirements) into the MBA tree.
                return cond->getType()->isIntegerTy(1)
                    && llvm::isa< llvm::ConstantInt >(inst->getOperand(1))
                    && llvm::isa< llvm::ConstantInt >(inst->getOperand(2));
            }

            // Everything else is held at its own width inside a tree evaluated
            // at the root's. A narrower node is zero-extended and masked back
            // to its width after every operation that can carry into the bits
            // above it, which is exact: reducing a ring computation modulo 2^n
            // commutes with computing it, the logical shift and the bitwise
            // operators keep an in-range value in range, and a constant is
            // already the value its own width gives it. A wider node is read
            // at the root's width where `WideNodeFitsTreeWidth` says that is
            // exact, and stays a leaf otherwise.
            const auto *ty = inst->getType();
            if (!ty->isIntegerTy()) {
                return false;
            }
            if (ty->getIntegerBitWidth() > bw) {
                return WideNodeFitsTreeWidth(inst, bw);
            }

            // A zero extension is the identity on a value held zero-extended.
            //
            // A sign extension is the same value with the source's top bit
            // copied into every bit above it, which on a value held
            // zero-extended is `(v ^ 2^(n-1)) - 2^(n-1)` for a source of `n`
            // bits: flipping the sign bit adds or subtracts `2^(n-1)`, and
            // subtracting it back leaves `v` where the bit was clear and `v`
            // with every higher bit set where it was set. That is a ring
            // expression in the operators the model already has, exact at any
            // width, so a sign extension is as transparent as a zero
            // extension. It used to be modelled from an `i1` only - the same
            // formula with `n = 1`, where it reads as a negation - and from
            // anything wider the extension was a leaf, which cut the value it
            // widens off from every other reading of that value: the obfuscator
            // writes `zext(x ^ m) ^ sext(m)` for `sext x`, and with the `sext`
            // a leaf the two halves of that identity never meet.
            if (inst->getOpcode() == llvm::Instruction::ZExt) {
                return inst->getOperand(0)->getType()->isIntegerTy();
            }
            if (inst->getOpcode() == llvm::Instruction::SExt) {
                // Asked of the same helper the two readings below use, so a
                // sign extension the model has no expression for stays a leaf
                // rather than being collected and then read as a zero
                // extension.
                return SignBitOfExtensionSource(inst, bw) != 0;
            }

            // A truncation is a mask. The value it narrows may be wider than
            // the tree: the tree then holds that value's low `bw` bits, and a
            // mask that keeps a subset of them is exact whatever sits above.
            if (inst->getOpcode() == llvm::Instruction::Trunc) {
                return inst->getOperand(0)->getType()->isIntegerTy();
            }

            // An arithmetic right shift is the logical one with the sign copied
            // into the bits it vacated, which is a ring expression at the
            // value's own width - asked of the same helper the two readings
            // below use, so a shift the model has no expression for stays a
            // leaf rather than being collected and then read as a logical one.
            if (inst->getOpcode() == llvm::Instruction::AShr) {
                return AShrSignBit(inst, bw) != 0;
            }

            // The model shifts by constants only. A shift by a variable amount
            // collected into the tree leaves the tree with no expression at all
            // - and so with nothing to prove a rewrite against - where as a leaf
            // it is one more variable.
            if ((inst->getOpcode() == llvm::Instruction::Shl
                 || inst->getOpcode() == llvm::Instruction::LShr)
                && !llvm::isa< llvm::ConstantInt >(inst->getOperand(1)))
            {
                return false;
            }

            return true;
        }

        // True when an incoming value of `phi` leads back to `phi`, i.e. it
        // carries a value around a loop.
        //
        // Such a phi must not be treated as transparent. Following the arm would
        // re-enter the phi, and the recursion guards downstream break that cycle
        // by substituting literal zero -- so a counter like
        // `phi [1, entry], [iv + 1, body]` gets modelled as the constant `0 + 1`.
        // That is not a conservative approximation but a different function, and
        // both the evaluator and the AST agree on it, so the solver confirms a
        // rewrite of an expression the program never computes. Worse, the arm
        // divergence check then compares the folded `1` against the entry arm's
        // literal `1`, finds them equal, and ratifies the transparency.
        bool PhiIsLoopCarried(llvm::PHINode *phi) {
            // Cap the walk so a wide operand graph cannot make detection
            // quadratic in the size of the surrounding function.
            constexpr unsigned kMaxVisited = 512;

            llvm::DenseSet< llvm::Value * > seen;
            llvm::SmallVector< llvm::Value *, 16 > work;
            for (llvm::Value *inc : phi->incoming_values()) {
                work.push_back(inc);
            }

            while (!work.empty()) {
                llvm::Value *v = work.pop_back_val();
                if (v == phi) {
                    return true;
                }
                if (!seen.insert(v).second) {
                    continue;
                }
                // Out of budget is not "no cycle": the walk has not looked at
                // everything the phi reaches, and reading a loop-carried phi
                // as transparent is the miscompilation described above.
                if (seen.size() > kMaxVisited) {
                    return true;
                }
                auto *inst = llvm::dyn_cast< llvm::Instruction >(v);
                if (inst == nullptr) {
                    continue;
                }
                for (llvm::Use &use : inst->operands()) {
                    work.push_back(use.get());
                }
            }
            return false;
        }

        // BFS from root following operands.  MBA-opcode instructions
        // are added to tree_insts; everything else becomes a leaf.
        // PHI nodes are treated as transparent when all incoming
        // values are MBA opcodes — the first arm is followed and a
        // redirect entry is recorded for evaluation / expr building.
        //
        // `max_nodes`, when non-zero, stops the tree at that many instructions:
        // once the budget is spent every value still to be visited is kept as a
        // leaf rather than expanded. The walk is breadth-first, so the budget
        // buys the nodes nearest the root and the result is a connected prefix
        // of the full tree.
        //
        // `cut_arith_under_bitwise` keeps every arithmetic value that a bitwise
        // operator reads as a leaf, whatever it is computed from. That is the
        // boundary the semilinear reading needs: an atom is a bitwise function
        // of its variables, so `(a + b) ^ c` has one only with `a + b` as the
        // variable, and an expansion past it dissolves the identity it takes
        // part in rather than exposing another.
        //
        // `opaque`, when given, names values to keep as leaves wherever the
        // walk meets them (see `SharedCutMbaCandidate`). The root is never one.
        //
        // `reads_as`, when given, names values the caller wants read as
        // something else - zero, for a summand left out of a sum group (see
        // `SumGroupSliceMbaCandidates`). The substitution is recorded where a
        // transparent phi's is, so every later reading of the tree follows it
        // too: the expression, the probe plan and the fingerprint all consult
        // that map. What the value stands for is walked in its place, so
        // nothing below it reaches the tree.
        void CollectTree(
            llvm::Instruction *root, uint32_t bw,
            llvm::SmallVector< llvm::Instruction *, 16 > &tree_insts,
            std::vector< llvm::Value * > &leaves,
            llvm::DenseMap< llvm::Value *, llvm::Value * > &phi_redirects,
            bool try_phi_transparency = true, uint32_t max_nodes = 0,
            bool cut_arith_under_bitwise = false, uint32_t max_tree_nodes = 0,
            const llvm::DenseSet< const llvm::Value * > *opaque = nullptr,
            const llvm::DenseMap< llvm::Value *, llvm::Value * > *reads_as = nullptr,
            NarrowReading narrow_comparisons = NarrowReading::kNone,
            uint64_t root_demanded = UINT64_MAX
        ) {
            // A re-cut's budget and the cap on any collection are both
            // budgets on the same walk; the tighter one applies.
            const uint32_t budget = max_nodes == 0 ? max_tree_nodes
                : max_tree_nodes == 0                ? max_nodes
                                                     : std::min(max_nodes, max_tree_nodes);

            const uint64_t full = Bitmask(bw);
            const auto value_mask = [&](const llvm::Value *v) -> uint64_t {
                if (v == nullptr || !v->getType()->isIntegerTy()) {
                    return full;
                }
                const uint32_t iw = v->getType()->getIntegerBitWidth();
                return iw < bw ? Bitmask(iw) : full;
            };
            const uint64_t start_dem =
                (root_demanded & value_mask(root)) == 0 ? value_mask(root) : (root_demanded & value_mask(root));

            // True when integer value `v` (of width `2 <= iw <= 64`) can be proved
            // never to equal `INT_MIN` (`1 << (iw - 1)`).
            const auto cannot_be_signed_min = [](const llvm::Value *v, const llvm::DataLayout &dl) -> bool {
                if (v == nullptr || !v->getType()->isIntegerTy()) {
                    return false;
                }
                const uint32_t w = v->getType()->getIntegerBitWidth();
                if (w < 2 || w > 64) {
                    return false;
                }
                if (llvm::ComputeNumSignBits(const_cast< llvm::Value * >(v), dl) >= 2) {
                    return true;
                }
                const llvm::KnownBits kb = llvm::computeKnownBits(v, dl);
                if (kb.isNonNegative() || kb.One.trunc(w - 1).getBoolValue()) {
                    return true;
                }
                // Check `trunc(or(select(c, C1, C2), Y))` / `or(select(c, C1, C2), Y)`
                // where `Y` has top 2 bits zero and both `C1`, `C2` have equal top 2 bits
                // (standard lowered `ashr`), so `bit_{w-1}(v) == bit_{w-2}(v)` always.
                const llvm::Value *cur = v;
                if (const auto *tr = llvm::dyn_cast< llvm::TruncInst >(cur)) {
                    cur = tr->getOperand(0);
                }
                if (const auto *bo = llvm::dyn_cast< llvm::BinaryOperator >(cur);
                    bo != nullptr && bo->getOpcode() == llvm::Instruction::Or)
                {
                    const uint64_t top2_mask = (uint64_t{ 3 } << (w - 2));
                    for (unsigned side = 0; side < 2; ++side) {
                        const auto *sel = llvm::dyn_cast< llvm::SelectInst >(bo->getOperand(side));
                        const llvm::Value *other = bo->getOperand(1 - side);
                        if (sel == nullptr) {
                            continue;
                        }
                        const auto *ct = llvm::dyn_cast< llvm::ConstantInt >(sel->getTrueValue());
                        const auto *cf = llvm::dyn_cast< llvm::ConstantInt >(sel->getFalseValue());
                        if (ct == nullptr || cf == nullptr) {
                            continue;
                        }
                        const uint64_t tv = LowWord(ct) & top2_mask;
                        const uint64_t fv = LowWord(cf) & top2_mask;
                        if ((tv != 0 && tv != top2_mask) || (fv != 0 && fv != top2_mask)) {
                            continue;
                        }
                        const llvm::KnownBits okb = llvm::computeKnownBits(other, dl);
                        const uint32_t ow         = other->getType()->getIntegerBitWidth();
                        if (ow >= w && okb.Zero.extractBits(2, w - 2).isAllOnes()) {
                            return true;
                        }
                    }
                }
                return false;
            };

            // Exact constant value of `inst` on demanded bits `dem`, when none of
            // its non-constant operands can affect any bit in `dem`.
            const auto constant_on_demand =
                [&](const llvm::Instruction *inst, uint64_t dem) -> std::optional< uint64_t > {
                if (!inst->getType()->isIntegerTy() || inst->getType()->getIntegerBitWidth() > 64) {
                    return std::nullopt;
                }
                const uint32_t iw   = inst->getType()->getIntegerBitWidth();
                const uint64_t vmask = value_mask(inst);
                dem &= vmask;
                if (dem == 0) {
                    return uint64_t{ 0 };
                }
                const uint32_t low_w = static_cast< uint32_t >(64 - std::countl_zero(dem));
                switch (inst->getOpcode()) {
                    case llvm::Instruction::And:
                        for (unsigned s = 0; s < 2; ++s) {
                            if (const auto *ci = llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(s))) {
                                if ((dem & LowWord(ci)) == 0) {
                                    return uint64_t{ 0 };
                                }
                            }
                        }
                        return std::nullopt;
                    case llvm::Instruction::Or:
                        for (unsigned s = 0; s < 2; ++s) {
                            if (const auto *ci = llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(s))) {
                                const uint64_t cv = LowWord(ci) & vmask;
                                if ((dem & ~cv) == 0) {
                                    return cv & dem;
                                }
                            }
                        }
                        return std::nullopt;
                    case llvm::Instruction::Shl:
                        if (const auto *ci = llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(1))) {
                            const uint64_t sh = ci->getValue().getLimitedValue(64);
                            if (sh >= bw || sh >= iw || ((dem >> sh) & vmask) == 0) {
                                return uint64_t{ 0 };
                            }
                        }
                        return std::nullopt;
                    case llvm::Instruction::LShr:
                        if (const auto *ci = llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(1))) {
                            const uint64_t sh = ci->getValue().getLimitedValue(64);
                            if (sh >= bw || (iw <= bw && sh >= iw) || ((dem << sh) & vmask) == 0) {
                                return uint64_t{ 0 };
                            }
                        }
                        return std::nullopt;
                    case llvm::Instruction::ZExt: {
                        const auto *src_ty = llvm::dyn_cast< llvm::IntegerType >(inst->getOperand(0)->getType());
                        if (src_ty != nullptr) {
                            const uint64_t sm = Bitmask(std::min< uint32_t >(src_ty->getBitWidth(), bw));
                            if ((dem & sm) == 0) {
                                return uint64_t{ 0 };
                            }
                        }
                        return std::nullopt;
                    }
                    case llvm::Instruction::Mul:
                        for (unsigned s = 0; s < 2; ++s) {
                            if (const auto *ci = llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(s))) {
                                const uint64_t cv = LowWord(ci) & vmask;
                                if (cv == 0) {
                                    return uint64_t{ 0 };
                                }
                                const uint32_t tz = static_cast< uint32_t >(std::countr_zero(cv));
                                if (tz >= low_w || (std::has_single_bit(cv) && ((dem >> tz) & vmask) == 0)) {
                                    return uint64_t{ 0 };
                                }
                            }
                        }
                        return std::nullopt;
                    case llvm::Instruction::Sub: {
                        // `bit_{w-1}(smax(X, 0) - X)` is `1` iff `X == INT_MIN`; when `X`
                        // is provably never `INT_MIN`, the sign bit of `smax(X, 0) - X` is 0.
                        if (iw >= 2 && dem == (uint64_t{ 1 } << (iw - 1))) {
                            if (const auto *mm = MinMaxOf(inst->getOperand(0));
                                mm != nullptr && mm->getIntrinsicID() == llvm::Intrinsic::smax)
                            {
                                const llvm::Value *x = inst->getOperand(1);
                                const llvm::Value *a0 = mm->getArgOperand(0);
                                const llvm::Value *a1 = mm->getArgOperand(1);
                                const bool matches =
                                    (a0 == x && llvm::isa< llvm::ConstantInt >(a1)
                                     && llvm::cast< llvm::ConstantInt >(a1)->isZero())
                                    || (a1 == x && llvm::isa< llvm::ConstantInt >(a0)
                                        && llvm::cast< llvm::ConstantInt >(a0)->isZero());
                                if (matches && inst->getModule() != nullptr
                                    && cannot_be_signed_min(x, inst->getModule()->getDataLayout()))
                                {
                                    return uint64_t{ 0 };
                                }
                            }
                        }
                        return std::nullopt;
                    }
                    case llvm::Instruction::Select:
                        if (const auto *ct = llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(1));
                            ct != nullptr)
                        {
                            if (const auto *ce = llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(2));
                                ce != nullptr)
                            {
                                const uint64_t tv = LowWord(ct) & vmask;
                                const uint64_t ev = LowWord(ce) & vmask;
                                if (((tv ^ ev) & dem) == 0) {
                                    return tv & dem;
                                }
                            }
                        }
                        return std::nullopt;
                    default:
                        break;
                }
                if (const auto *fsh = FunnelShiftOf(inst)) {
                    const auto [amount, width] = FunnelShiftAmount(*fsh);
                    const bool kLeft           = fsh->getIntrinsicID() == llvm::Intrinsic::fshl;
                    const uint64_t wmask       = Bitmask(static_cast< uint32_t >(width));
                    const llvm::Value *a       = fsh->getArgOperand(0);
                    const llvm::Value *b       = fsh->getArgOperand(1);
                    if (amount == 0) {
                        if (kLeft) {
                            if (const auto *ci = llvm::dyn_cast< llvm::ConstantInt >(a)) {
                                return LowWord(ci) & dem;
                            }
                        } else {
                            if (const auto *ci = llvm::dyn_cast< llvm::ConstantInt >(b)) {
                                return LowWord(ci) & dem;
                            }
                        }
                        return std::nullopt;
                    }
                    const uint64_t left  = kLeft ? amount : width - amount;
                    const uint64_t right = width - left;
                    const uint64_t dem_a = left < 64 ? ((dem >> left) & wmask) : 0;
                    const uint64_t dem_b = right < 64 ? ((dem << right) & wmask) : 0;
                    if (dem_a == 0 && dem_b == 0) {
                        return uint64_t{ 0 };
                    }
                    if (dem_a == 0) {
                        if (const auto *ci = llvm::dyn_cast< llvm::ConstantInt >(b)) {
                            return ((LowWord(ci) & wmask) >> right) & dem;
                        }
                    }
                    if (dem_b == 0) {
                        if (const auto *ci = llvm::dyn_cast< llvm::ConstantInt >(a)) {
                            return (((LowWord(ci) & wmask) << left) & wmask) & dem;
                        }
                    }
                }
                return std::nullopt;
            };

            llvm::DenseMap< llvm::Value *, uint64_t > demanded_of;
            llvm::DenseMap< llvm::Value *, uint64_t > processed_dem;
            llvm::DenseSet< llvm::Value * > decided;
            llvm::DenseSet< llvm::Value * > in_tree_set;
            llvm::DenseSet< llvm::Value * > in_leaf_set;
            // Each entry says whether the value was reached through a bitwise
            // reader, which is what decides the boundary cut.
            std::queue< std::pair< llvm::Value *, bool > > work;
            const auto enqueue = [&](llvm::Value *op, bool op_from_bitwise, uint64_t op_dem) {
                if (op == nullptr || llvm::isa< llvm::ConstantInt >(op)) {
                    return;
                }
                const uint64_t vm = value_mask(op);
                op_dem &= vm;
                // Keep dead PHINodes conservative so we never inject a PHINode key
                // into `phi_redirects` (reserved for transparent PHIs).
                if (op_dem == 0 && llvm::isa< llvm::PHINode >(op)) {
                    op_dem = vm;
                }
                if (op_dem == 0) {
                    return;
                }
                uint64_t &cur = demanded_of[op];
                const uint64_t merged = cur | op_dem;
                if (merged == cur && decided.contains(op)) {
                    return;
                }
                cur = merged;
                work.push({ op, op_from_bitwise });
            };

            demanded_of[root] = start_dem;
            work.push({ root, false });

            while (!work.empty()) {
                auto [v, from_bitwise] = work.front();
                work.pop();
                const uint64_t dem = demanded_of.lookup(v);
                if (decided.contains(v) && processed_dem.lookup(v) == dem) {
                    continue;
                }
                const bool first_visit = decided.insert(v).second;
                processed_dem[v]       = dem;

                auto *inst = llvm::dyn_cast< llvm::Instruction >(v);

                // Read as something else, on the caller's word, before any
                // other reading of the value is considered.
                if (reads_as != nullptr && v != root) {
                    if (auto it = reads_as->find(v); it != reads_as->end()) {
                        phi_redirects[v] = it->second;
                        enqueue(it->second, from_bitwise, dem);
                        continue;
                    }
                }

                // Already classified as a leaf on an earlier arrival: leaves have
                // no children to propagate demanded bits into.
                if (!first_visit && in_leaf_set.contains(v)) {
                    continue;
                }

                // Already classified as a transparent phi: re-propagate any newly
                // demanded bits to its redirected arm.
                if (!first_visit && llvm::isa< llvm::PHINode >(v)) {
                    if (auto it = phi_redirects.find(v); it != phi_redirects.end()) {
                        enqueue(it->second, from_bitwise, dem);
                    }
                    continue;
                }

                if (first_visit) {
                    // Out of budget: the node is whatever it computes, not how it
                    // computes it. Constants stay constants — turning one into a
                    // variable would only widen the signature with a column that
                    // never varies.
                    if (budget != 0 && tree_insts.size() >= budget
                        && !llvm::isa< llvm::Constant >(v))
                    {
                        if (in_leaf_set.insert(v).second) {
                            leaves.push_back(v);
                        }
                        continue;
                    }

                    if (v != root
                        && ((opaque != nullptr && opaque->contains(v))
                            || (held_product_kind != 0 && inst != nullptr && inst->hasMetadataOtherThanDebugLoc()
                                && inst->getMetadata(held_product_kind) != nullptr)))
                    {
                        if (in_leaf_set.insert(v).second) {
                            leaves.push_back(v);
                        }
                        continue;
                    }
                }

                if ((inst != nullptr) && IsMbaInstruction(inst)
                    && FitsTreeWidth(inst, bw, narrow_comparisons)) {
                    if (first_visit) {
                        // A saturating operation carries between bits like the
                        // addition it is.
                        if (cut_arith_under_bitwise && from_bitwise
                            && (IsArithmeticOpcode(inst->getOpcode()) || SaturatingOf(inst) != nullptr))
                        {
                            if (in_leaf_set.insert(v).second) {
                                leaves.push_back(v);
                            }
                            continue;
                        }
                    }

                    // A chain of `ptradd`s is taken whole or not at all: the
                    // node's value is the sum of the indices, so an inner step
                    // left outside the tree would stand for the pointer it
                    // computes and the two readings would disagree.
                    if (const auto *root_gep = ByteGepOf(inst)) {
                        if (first_visit) {
                            const auto *int_base    = ByteGepIntBase(root_gep);
                            const llvm::Value *step = inst;
                            while (const auto *ptradd = ByteGepOf(step)) {
                                auto *node = const_cast< llvm::GetElementPtrInst * >(ptradd);
                                if (node != inst) {
                                    if (!decided.insert(node).second) {
                                        break;
                                    }
                                    demanded_of[node]   = full;
                                    processed_dem[node] = full;
                                    in_tree_set.insert(node);
                                    tree_insts.push_back(node);
                                }
                                enqueue(node->getOperand(1), from_bitwise, full);
                                step = node->getPointerOperand();
                            }
                            if (int_base != nullptr) {
                                auto *itp = const_cast< llvm::IntToPtrInst * >(int_base);
                                if (decided.insert(itp).second) {
                                    demanded_of[itp]   = full;
                                    processed_dem[itp] = full;
                                    in_tree_set.insert(itp);
                                    tree_insts.push_back(itp);
                                }
                                enqueue(itp->getOperand(0), from_bitwise, full);
                            }
                            if (in_tree_set.insert(inst).second) {
                                tree_insts.push_back(inst);
                            }
                        }
                        continue;
                    }
                    if (in_tree_set.insert(inst).second) {
                        tree_insts.push_back(inst);
                    }
                    // Stop descending into operands that cannot affect any demanded bit
                    // of `inst`. If a later DAG path raises `demanded_of[inst]`, `inst`
                    // will be re-visited with the widened mask.
                    if (v != root && constant_on_demand(inst, dem).has_value()) {
                        continue;
                    }
                    if (const auto *fsh = FunnelShiftOf(inst)) {
                        // The callee and the amount are not values to follow.
                        const auto [amount, width] = FunnelShiftAmount(*fsh);
                        const bool kLeft           = fsh->getIntrinsicID() == llvm::Intrinsic::fshl;
                        const uint64_t wmask       = Bitmask(static_cast< uint32_t >(width));
                        if (amount == 0) {
                            enqueue(fsh->getArgOperand(kLeft ? 0 : 1), true, dem & wmask);
                        } else {
                            const uint64_t left  = kLeft ? amount : width - amount;
                            const uint64_t right = width - left;
                            const uint64_t dem_a = left < 64 ? ((dem >> left) & wmask) : 0;
                            const uint64_t dem_b = right < 64 ? ((dem << right) & wmask) : 0;
                            enqueue(fsh->getArgOperand(0), true, dem_a);
                            enqueue(fsh->getArgOperand(1), true, dem_b);
                        }
                        continue;
                    }
                    // A reversal of bits reads its operand bit by bit.
                    if (const auto *reverse = BitReverseOf(inst)) {
                        enqueue(reverse->getArgOperand(0), true, value_mask(reverse->getArgOperand(0)));
                        continue;
                    }
                    if (const auto *ctpop = CtPopOf(inst)) {
                        enqueue(ctpop->getArgOperand(0), true, value_mask(ctpop->getArgOperand(0)));
                        continue;
                    }
                    // The overflow of a subtraction reads what it subtracts, the
                    // way a subtraction does; the call it is taken from is part of
                    // the tree, so the tree's identity tells two of them apart.
                    if (const auto overflow = OverflowOf(inst)) {
                        auto *op = const_cast< llvm::IntrinsicInst * >(overflow->op);
                        if (decided.insert(op).second) {
                            demanded_of[op]   = full;
                            processed_dem[op] = full;
                            in_tree_set.insert(op);
                            tree_insts.push_back(op);
                        }
                        enqueue(overflow->op->getArgOperand(0), false, value_mask(overflow->op->getArgOperand(0)));
                        enqueue(overflow->op->getArgOperand(1), false, value_mask(overflow->op->getArgOperand(1)));
                        continue;
                    }
                    // A byte swap reads its operand bit by bit, like the shifts
                    // and masks it expands to.
                    if (const auto *bswap = ByteSwapOf(inst)) {
                        enqueue(bswap->getArgOperand(0), true, value_mask(bswap->getArgOperand(0)));
                        continue;
                    }
                    // A minimum or maximum picks between two whole words, which
                    // is what a comparison feeding a `select` does, so its
                    // operands are followed the way a `select`'s arms are.
                    if (const auto *minmax = MinMaxOf(inst)) {
                        enqueue(minmax->getArgOperand(0), from_bitwise, value_mask(minmax->getArgOperand(0)));
                        enqueue(minmax->getArgOperand(1), from_bitwise, value_mask(minmax->getArgOperand(1)));
                        continue;
                    }
                    // An absolute value negates its operand on one arm, which
                    // reads it the way a subtraction does. The poison flag is
                    // not a value to follow.
                    if (const auto *abs = AbsOf(inst)) {
                        enqueue(abs->getArgOperand(0), false, value_mask(abs->getArgOperand(0)));
                        continue;
                    }
                    // A saturating operation adds or subtracts its operands
                    // before it compares anything, so it reads them the way an
                    // addition does.
                    if (const auto *saturating = SaturatingOf(inst)) {
                        enqueue(saturating->getArgOperand(0), false, value_mask(saturating->getArgOperand(0)));
                        enqueue(saturating->getArgOperand(1), false, value_mask(saturating->getArgOperand(1)));
                        continue;
                    }
                    // A freeze is not an operator, so it neither starts nor
                    // stops a bitwise reading: the boundary cut has to see the
                    // same thing through it that it would see without it.
                    if (IsTransparentFreeze(inst)) {
                        enqueue(inst->getOperand(0), from_bitwise, dem);
                        continue;
                    }
                    const bool kReadsBitwise = IsBitwiseReaderOpcode(inst->getOpcode());
                    const uint32_t iw = inst->getType()->isIntegerTy()
                        ? inst->getType()->getIntegerBitWidth()
                        : bw;
                    const uint64_t vmask = value_mask(inst);
                    const uint64_t eff_dem = dem & vmask;
                    const uint32_t low_w =
                        eff_dem == 0 ? 0 : static_cast< uint32_t >(64 - std::countl_zero(eff_dem));
                    const uint64_t carry_mask = low_w == 0 ? 0 : Bitmask(low_w);
                    switch (inst->getOpcode()) {
                        case llvm::Instruction::And:
                            if (const auto *ci = llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(1))) {
                                enqueue(inst->getOperand(0), kReadsBitwise, eff_dem & LowWord(ci));
                            } else if (const auto *ci = llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(0))) {
                                enqueue(inst->getOperand(1), kReadsBitwise, eff_dem & LowWord(ci));
                            } else {
                                enqueue(inst->getOperand(0), kReadsBitwise, eff_dem);
                                enqueue(inst->getOperand(1), kReadsBitwise, eff_dem);
                            }
                            break;
                        case llvm::Instruction::Or:
                            if (const auto *ci = llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(1))) {
                                enqueue(inst->getOperand(0), kReadsBitwise, eff_dem & ~LowWord(ci));
                            } else if (const auto *ci = llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(0))) {
                                enqueue(inst->getOperand(1), kReadsBitwise, eff_dem & ~LowWord(ci));
                            } else {
                                enqueue(inst->getOperand(0), kReadsBitwise, eff_dem);
                                enqueue(inst->getOperand(1), kReadsBitwise, eff_dem);
                            }
                            break;
                        case llvm::Instruction::Xor:
                            enqueue(inst->getOperand(0), kReadsBitwise, eff_dem);
                            enqueue(inst->getOperand(1), kReadsBitwise, eff_dem);
                            break;
                        case llvm::Instruction::Shl:
                            if (const auto *ci = llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(1))) {
                                const uint64_t sh = ci->getValue().getLimitedValue(64);
                                const uint64_t d = (sh >= bw || sh >= iw) ? 0 : ((eff_dem >> sh) & vmask);
                                enqueue(inst->getOperand(0), kReadsBitwise, d);
                            } else {
                                enqueue(inst->getOperand(0), kReadsBitwise, vmask);
                            }
                            break;
                        case llvm::Instruction::LShr:
                            if (const auto *ci = llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(1))) {
                                const uint64_t sh = ci->getValue().getLimitedValue(64);
                                const uint64_t d =
                                    (sh >= bw || (iw <= bw && sh >= iw)) ? 0 : ((eff_dem << sh) & vmask);
                                enqueue(inst->getOperand(0), kReadsBitwise, d);
                            } else {
                                enqueue(inst->getOperand(0), kReadsBitwise, vmask);
                            }
                            break;
                        case llvm::Instruction::AShr:
                            if (const auto *ci = llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(1))) {
                                const uint64_t sh = ci->getValue().getLimitedValue(64);
                                if (sh < iw) {
                                    uint64_t d = (sh < 64) ? ((eff_dem << sh) & Bitmask(iw)) : 0;
                                    if ((eff_dem & (~Bitmask(iw - static_cast< uint32_t >(sh)) & Bitmask(iw))) != 0) {
                                        d |= (uint64_t{ 1 } << (iw - 1));
                                    }
                                    enqueue(inst->getOperand(0), kReadsBitwise, d);
                                }
                            } else {
                                enqueue(inst->getOperand(0), kReadsBitwise, vmask);
                            }
                            break;
                        case llvm::Instruction::ZExt:
                        case llvm::Instruction::Trunc:
                            enqueue(inst->getOperand(0), kReadsBitwise, eff_dem);
                            break;
                        case llvm::Instruction::SExt: {
                            const uint32_t sw = inst->getOperand(0)->getType()->getIntegerBitWidth();
                            if (sw >= bw) {
                                enqueue(inst->getOperand(0), kReadsBitwise, eff_dem);
                            } else {
                                uint64_t d = eff_dem & Bitmask(sw);
                                if ((eff_dem & ~Bitmask(sw)) != 0) {
                                    d |= (uint64_t{ 1 } << (sw - 1));
                                }
                                enqueue(inst->getOperand(0), kReadsBitwise, d);
                            }
                            break;
                        }
                        case llvm::Instruction::Add:
                        case llvm::Instruction::Sub:
                            enqueue(inst->getOperand(0), kReadsBitwise, carry_mask);
                            enqueue(inst->getOperand(1), kReadsBitwise, carry_mask);
                            break;
                        case llvm::Instruction::Mul:
                            if (const auto *ci = llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(1))) {
                                const uint64_t cv = LowWord(ci) & vmask;
                                if (cv != 0) {
                                    const uint32_t tz = static_cast< uint32_t >(std::countr_zero(cv));
                                    if (tz < low_w) {
                                        const uint64_t d = std::has_single_bit(cv)
                                            ? ((eff_dem >> tz) & vmask)
                                            : Bitmask(low_w - tz);
                                        enqueue(inst->getOperand(0), kReadsBitwise, d);
                                    }
                                }
                            } else if (const auto *ci = llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(0))) {
                                const uint64_t cv = LowWord(ci) & vmask;
                                if (cv != 0) {
                                    const uint32_t tz = static_cast< uint32_t >(std::countr_zero(cv));
                                    if (tz < low_w) {
                                        const uint64_t d = std::has_single_bit(cv)
                                            ? ((eff_dem >> tz) & vmask)
                                            : Bitmask(low_w - tz);
                                        enqueue(inst->getOperand(1), kReadsBitwise, d);
                                    }
                                }
                            } else {
                                enqueue(inst->getOperand(0), kReadsBitwise, carry_mask);
                                enqueue(inst->getOperand(1), kReadsBitwise, carry_mask);
                            }
                            break;
                        case llvm::Instruction::Select:
                            enqueue(inst->getOperand(0), kReadsBitwise, 1);
                            enqueue(inst->getOperand(1), kReadsBitwise, eff_dem);
                            enqueue(inst->getOperand(2), kReadsBitwise, eff_dem);
                            break;
                        case llvm::Instruction::ICmp: {
                            const auto *cmp = llvm::cast< llvm::ICmpInst >(inst);
                            llvm::Value *var_op = nullptr;
                            const llvm::ConstantInt *c_op = nullptr;
                            auto pred = cmp->getPredicate();
                            if (const auto *ci = llvm::dyn_cast< llvm::ConstantInt >(cmp->getOperand(1))) {
                                var_op = cmp->getOperand(0);
                                c_op   = ci;
                            } else if (const auto *ci = llvm::dyn_cast< llvm::ConstantInt >(cmp->getOperand(0))) {
                                var_op = cmp->getOperand(1);
                                c_op   = ci;
                                pred   = llvm::CmpInst::getSwappedPredicate(pred);
                            }
                            if (var_op != nullptr && c_op != nullptr && var_op->getType()->isIntegerTy()
                                && var_op->getType()->getIntegerBitWidth() <= 64)
                            {
                                const uint32_t xw = var_op->getType()->getIntegerBitWidth();
                                const bool is_sign_test =
                                    ((pred == llvm::CmpInst::ICMP_SLT || pred == llvm::CmpInst::ICMP_SGE)
                                     && c_op->isZero())
                                    || ((pred == llvm::CmpInst::ICMP_SGT || pred == llvm::CmpInst::ICMP_SLE)
                                        && c_op->isMinusOne());
                                if (is_sign_test) {
                                    enqueue(var_op, kReadsBitwise, uint64_t{ 1 } << (xw - 1));
                                    break;
                                }
                            }
                            for (auto &op : inst->operands()) {
                                enqueue(op.get(), kReadsBitwise, value_mask(op.get()));
                            }
                            break;
                        }
                        default:
                            for (auto &op : inst->operands()) {
                                enqueue(op.get(), kReadsBitwise, value_mask(op.get()));
                            }
                            break;
                    }
                } else if (auto *phi = llvm::dyn_cast< llvm::PHINode >(v)) {
                    // Check if every incoming value is an instruction the
                    // walk reads (or a constant) - the same predicate the walk
                    // itself asks, so a rotate, a byte swap or a minimum is an
                    // arm as much as an `add` is. If so, treat the phi as
                    // transparent and follow the first arm.
                    bool all_mba = phi->getNumIncomingValues() > 0;
                    const llvm::Value *first_inc = all_mba ? phi->getIncomingValue(0) : nullptr;
                    const auto *first_inst = llvm::dyn_cast_or_null< llvm::Instruction >(first_inc);
                    const auto *first_ci   = llvm::dyn_cast_or_null< llvm::ConstantInt >(first_inc);
                    for (unsigned i = 0; i < phi->getNumIncomingValues(); ++i) {
                        auto *inc = phi->getIncomingValue(i);
                        if (auto *ci = llvm::dyn_cast< llvm::ConstantInt >(inc)) {
                            if (first_ci == nullptr || first_ci->getValue() != ci->getValue()) {
                                all_mba = false;
                                break;
                            }
                            continue;
                        }
                        auto *inc_inst = llvm::dyn_cast< llvm::Instruction >(inc);
                        if ((inc_inst == nullptr) || first_inst == nullptr
                            || inc_inst->getOpcode() != first_inst->getOpcode()
                            || !IsMbaInstruction(inc_inst)
                            || !FitsTreeWidth(inc_inst, bw, narrow_comparisons))
                        {
                            all_mba = false;
                            break;
                        }
                    }

                    if (all_mba && try_phi_transparency && !PhiIsLoopCarried(phi)) {
                        auto *chosen       = phi->getIncomingValue(0);
                        phi_redirects[phi] = chosen;
                        enqueue(chosen, from_bitwise, dem);
                    } else {
                        if (in_leaf_set.insert(v).second) {
                            leaves.push_back(v);
                        }
                    }
                } else {
                    if (!llvm::isa< llvm::ConstantInt >(v)) {
                        if (in_leaf_set.insert(v).second) {
                            leaves.push_back(v);
                        }
                    }
                }
            }

            // Finalize constant substitutions for tree instructions (and dead
            // operands of non-constant instructions such as `fshl`/`root`) whose
            // final total demanded mask across all DAG paths proved them dead or
            // constant. Both `TreeEvalPlan` and `BuildExprFromIRImpl` consult
            // `phi_redirects` identically.
            for (llvm::Instruction *ti : tree_insts) {
                if (ti != root) {
                    if (auto c = constant_on_demand(ti, demanded_of.lookup(ti))) {
                        phi_redirects[ti] = llvm::ConstantInt::get(ti->getType(), *c);
                        continue;
                    }
                }
                const auto check_dead_op = [&](llvm::Value *op) {
                    if (op != nullptr && !llvm::isa< llvm::ConstantInt >(op)
                        && !llvm::isa< llvm::PHINode >(op) && op->getType()->isIntegerTy()
                        && demanded_of.lookup(op) == 0 && !phi_redirects.contains(op))
                    {
                        phi_redirects[op] = llvm::ConstantInt::get(op->getType(), 0);
                    }
                };
                if (const auto *fsh = FunnelShiftOf(ti)) {
                    check_dead_op(fsh->getArgOperand(0));
                    check_dead_op(fsh->getArgOperand(1));
                } else if (!llvm::isa< llvm::CallBase >(ti) && ByteGepOf(ti) == nullptr
                           && !OverflowOf(ti).has_value())
                {
                    for (llvm::Value *op : ti->operands()) {
                        check_dead_op(op);
                    }
                }
            }
        }

        // Flattened, topologically ordered form of an MBA tree.
        //
        // Probe-based verification evaluates the same tree hundreds of
        // thousands of times, so the operand walk is lowered to a slot vector
        // once and each evaluation becomes a linear pass with no hashing and
        // no allocation.
        //
        // Lowering follows operands depth-first, which is what makes the
        // cycle rule below well defined: partially reconstructed trees can
        // still contain operand or phi cycles, so a back edge onto a node
        // that is still being lowered resolves to zero, while references
        // discovered after that node completes see its real value.
        // What LLVM's value tracking knows of each leaf's bits where the tree
        // reads it (`LeafBits`). Bits above a narrow leaf's own width are not
        // news - `NarrowWidth` masks them wherever the leaf is read - so only
        // the bits within that width count, and a leaf nothing is known about
        // carries nothing.
        std::vector< LeafBits > LeafBitsOf(
            const std::vector< llvm::Value * > &leaves, uint32_t bw, const llvm::DataLayout &layout,
            const llvm::Instruction *ctx = nullptr, bool spans_freeze = false
        ) {
            std::vector< LeafBits > facts(leaves.size());
            for (size_t i = 0; i < leaves.size(); ++i) {
                auto *leaf = leaves[i];
                if (!leaf->getType()->isIntegerTy() || leaf->getType()->getIntegerBitWidth() > 64) {
                    continue;
                }
                // Beneath a `freeze`, poison-derived KnownBits (`nsw`/`nuw`/`exact`/`disjoint`)
                // do not constrain the frozen value when the leaf is poison.
                if (spans_freeze && !llvm::isGuaranteedNotToBePoison(leaf, nullptr, ctx)) {
                    continue;
                }
                llvm::KnownBits known = llvm::computeKnownBits(leaf, layout, 0, nullptr, ctx);
                // LLVM's `computeKnownBits` caps recursion depth on `PHINode` at
                // `MaxAnalysisRecursionDepth - 1`, dropping known bits from 2-hop
                // incoming values such as `select(c, 1, lshr(x, 63))`. Intersecting
                // fresh depth-0 `computeKnownBits` across every non-self incoming
                // value (evaluated at its incoming block's terminator) is sound and
                // recovers exact known zero/one bits for acyclic/self-loop phis.
                if (const auto *phi = llvm::dyn_cast< llvm::PHINode >(leaf);
                    phi != nullptr && phi->getNumIncomingValues() > 0)
                {
                    const unsigned leaf_bw = leaf->getType()->getIntegerBitWidth();
                    llvm::KnownBits phi_known(leaf_bw);
                    bool have_arm = false;
                    for (unsigned arm = 0; arm < phi->getNumIncomingValues(); ++arm) {
                        const llvm::Value *in_val = phi->getIncomingValue(arm);
                        if (in_val == phi) {
                            continue;
                        }
                        const llvm::BasicBlock *in_bb = phi->getIncomingBlock(arm);
                        const llvm::Instruction *in_ctx =
                            in_bb != nullptr ? in_bb->getTerminator() : nullptr;
                        llvm::KnownBits arm_known =
                            llvm::computeKnownBits(in_val, layout, 0, nullptr, in_ctx);
                        if (!have_arm) {
                            phi_known = arm_known;
                            have_arm  = true;
                        } else {
                            phi_known = phi_known.intersectWith(arm_known);
                        }
                        if (phi_known.isUnknown()) {
                            break;
                        }
                    }
                    if (have_arm && !phi_known.isUnknown()) {
                        llvm::APInt merged_zero = known.Zero | phi_known.Zero;
                        llvm::APInt merged_one  = known.One | phi_known.One;
                        if (!merged_zero.intersects(merged_one)) {
                            known.Zero = merged_zero;
                            known.One  = merged_one;
                        }
                    }
                }
                const uint32_t narrow      = NarrowWidth(leaf, bw);
                const uint64_t own         = (narrow == 0 ? Bitmask(bw) : Bitmask(narrow));
                facts[i].zero              = known.Zero.getZExtValue() & own;
                facts[i].one               = known.One.getZExtValue() & own;
            }
            return facts;
        }

        class TreeEvalPlan
        {
          public:
            static TreeEvalPlan Build(
                llvm::Instruction *root, const std::vector< llvm::Value * > &leaves,
                uint32_t bitwidth,
                const llvm::DenseMap< llvm::Value *, llvm::Value * > &phi_redirects,
                const std::vector< LeafBits > &leaf_bits = {}
            ) {
                TreeEvalPlan plan;
                plan.mask_      = Bitmask(bitwidth);
                plan.bits_      = bitwidth;
                plan.leaf_bits_ = leaf_bits;

                llvm::DenseMap< llvm::Value *, uint32_t > leaf_index;
                for (size_t i = 0; i < leaves.size(); ++i) {
                    leaf_index.try_emplace(leaves[i], static_cast< uint32_t >(i));
                }

                // Slot 0 holds a literal zero. It backs both cycle back edges
                // and unsupported opcodes, which fold to zero.
                plan.consts_.push_back(0);
                plan.nodes_.push_back(Node{ .op = Op::kConst, .a = 0, .b = 0 });

                llvm::DenseMap< llvm::Value *, uint32_t > slot_of;
                llvm::DenseSet< llvm::Value * > in_progress;
                plan.Lower(root, leaf_index, phi_redirects, slot_of, in_progress);
                plan.root_ = slot_of.lookup(root);
                return plan;
            }

            size_t SlotCount() const { return nodes_.size(); }

            uint64_t Evaluate(
                const uint64_t *inputs, size_t num_inputs, std::vector< uint64_t > &slots
            ) const {
                if (slots.size() < nodes_.size()) {
                    slots.resize(nodes_.size());
                }
                const uint64_t mask = mask_;
                for (size_t i = 0; i < nodes_.size(); ++i) {
                    const Node &n = nodes_[i];
                    switch (n.op) {
                        case Op::kConst:
                            slots[i] = consts_[n.a];
                            break;
                        case Op::kInput:
                            slots[i] = n.a < num_inputs ? inputs[n.a] : 0;
                            break;
                        case Op::kMask:
                            slots[i] = slots[n.a] & mask;
                            break;
                        case Op::kAdd:
                            slots[i] = (slots[n.a] + slots[n.b]) & mask;
                            break;
                        case Op::kSub:
                            slots[i] = (slots[n.a] - slots[n.b]) & mask;
                            break;
                        case Op::kMul:
                            slots[i] = (slots[n.a] * slots[n.b]) & mask;
                            break;
                        case Op::kAnd:
                            slots[i] = (slots[n.a] & slots[n.b]) & mask;
                            break;
                        case Op::kOr:
                            slots[i] = (slots[n.a] | slots[n.b]) & mask;
                            break;
                        case Op::kXor:
                            slots[i] = (slots[n.a] ^ slots[n.b]) & mask;
                            break;
                        case Op::kShl:
                            slots[i] = ShiftLeft(slots[n.a], slots[n.b]) & mask;
                            break;
                        case Op::kLShr:
                            slots[i] = ShiftRight(slots[n.a], slots[n.b]) & mask;
                            break;
                        // Conditions are held as 0/1, so a plain test against
                        // zero matches the i1 the IR would have produced.
                        case Op::kSelect:
                            slots[i] = slots[n.a] != 0 ? slots[n.b] : slots[n.c];
                            break;
                        case Op::kCmpEq:
                            slots[i] = slots[n.a] == slots[n.b] ? 1 : 0;
                            break;
                        case Op::kCmpNe:
                            slots[i] = slots[n.a] != slots[n.b] ? 1 : 0;
                            break;
                        case Op::kCmpUlt:
                            slots[i] = slots[n.a] < slots[n.b] ? 1 : 0;
                            break;
                        case Op::kCmpUle:
                            slots[i] = slots[n.a] <= slots[n.b] ? 1 : 0;
                            break;
                        // Operands are masked to the tree width, so the sign
                        // bit has to be re-extended before comparing.
                        case Op::kCmpSlt:
                            slots[i] =
                                SignExtend(slots[n.a], bits_) < SignExtend(slots[n.b], bits_)
                                ? 1
                                : 0;
                            break;
                        case Op::kCmpSle:
                            slots[i] =
                                SignExtend(slots[n.a], bits_) <= SignExtend(slots[n.b], bits_)
                                ? 1
                                : 0;
                            break;
                        case Op::kCtPop:
                            slots[i] = static_cast< uint64_t >(std::popcount(slots[n.a] & Bitmask(n.b))) & mask;
                            break;
                        case Op::kCtPopParity:
                            slots[i] = static_cast< uint64_t >(std::popcount(slots[n.a] & Bitmask(n.b)) & 1) & mask;
                            break;
                    }
                }
                return slots[root_];
            }

          private:
            enum class Op : uint8_t {
                kConst,
                kInput,
                kMask,
                kAdd,
                kSub,
                kMul,
                kAnd,
                kOr,
                kXor,
                kShl,
                kLShr,
                kSelect,
                kCmpEq,
                kCmpNe,
                kCmpUlt,
                kCmpUle,
                kCmpSlt,
                kCmpSle,
                kCtPop,
                kCtPopParity,
            };

            struct Node
            {
                Op op;
                uint32_t a;
                uint32_t b;
                // Third operand, used only by kSelect.
                uint32_t c = 0;
            };

            static int64_t SignExtend(uint64_t v, uint32_t bits) {
                if (bits >= 64) {
                    return static_cast< int64_t >(v);
                }
                const uint64_t sign = 1ULL << (bits - 1);
                return static_cast< int64_t >((v ^ sign) - sign);
            }

            // Shift amounts come from an evaluated operand, so they are not
            // bounded by the type width. Saturate instead of shifting out of
            // range, matching ModShr's treatment of oversized amounts.
            static uint64_t ShiftLeft(uint64_t v, uint64_t amount) {
                return amount >= 64 ? 0 : v << amount;
            }

            static uint64_t ShiftRight(uint64_t v, uint64_t amount) {
                return amount >= 64 ? 0 : v >> amount;
            }

            uint32_t Emit(Op op, uint32_t a, uint32_t b) {
                auto slot = static_cast< uint32_t >(nodes_.size());
                nodes_.push_back(Node{ .op = op, .a = a, .b = b });
                return slot;
            }

            uint32_t Emit3(Op op, uint32_t a, uint32_t b, uint32_t c) {
                auto slot = static_cast< uint32_t >(nodes_.size());
                nodes_.push_back(Node{ .op = op, .a = a, .b = b, .c = c });
                return slot;
            }

            // Arithmetic ops mask their own result, but inputs are held raw, so
            // a comparison has to mask its operands itself: an out-of-range
            // probe value would otherwise order differently than the IR does.
            // gt/ge become lt/le with the operands swapped.
            template< typename LowerFn >
            uint32_t LowerCompare(llvm::ICmpInst &cmp, LowerFn &&lower) {
                uint32_t a = Emit(Op::kMask, lower(cmp.getOperand(0)), 0);
                uint32_t b = Emit(Op::kMask, lower(cmp.getOperand(1)), 0);
                // A signed comparison narrower than the tree, read as the same
                // signed comparison of the operands' sign extensions to the tree
                // width, `(v ^ 2^(n-1)) - 2^(n-1)` as a `sext` is read.
                if (const uint64_t sign = NarrowSignBit(cmp, bits_); sign != 0) {
                    const uint32_t bit = ConstSlot(sign);
                    a = Emit(Op::kMask, Emit(Op::kSub, Emit(Op::kXor, a, bit), bit), 0);
                    b = Emit(Op::kMask, Emit(Op::kSub, Emit(Op::kXor, b, bit), bit), 0);
                }

                switch (cmp.getPredicate()) { // NOLINT(hicpp-multiway-paths-covered)
                    case llvm::CmpInst::ICMP_EQ:
                        return Emit(Op::kCmpEq, a, b);
                    case llvm::CmpInst::ICMP_NE:
                        return Emit(Op::kCmpNe, a, b);
                    case llvm::CmpInst::ICMP_ULT:
                        return Emit(Op::kCmpUlt, a, b);
                    case llvm::CmpInst::ICMP_ULE:
                        return Emit(Op::kCmpUle, a, b);
                    case llvm::CmpInst::ICMP_UGT:
                        return Emit(Op::kCmpUlt, b, a);
                    case llvm::CmpInst::ICMP_UGE:
                        return Emit(Op::kCmpUle, b, a);
                    case llvm::CmpInst::ICMP_SLT:
                        return Emit(Op::kCmpSlt, a, b);
                    case llvm::CmpInst::ICMP_SLE:
                        return Emit(Op::kCmpSle, a, b);
                    case llvm::CmpInst::ICMP_SGT:
                        return Emit(Op::kCmpSlt, b, a);
                    case llvm::CmpInst::ICMP_SGE:
                        return Emit(Op::kCmpSle, b, a);
                    default:
                        return kZeroSlot;
                }
            }

            uint32_t Lower(
                llvm::Value *v, const llvm::DenseMap< llvm::Value *, uint32_t > &leaf_index,
                const llvm::DenseMap< llvm::Value *, llvm::Value * > &phi_redirects,
                llvm::DenseMap< llvm::Value *, uint32_t > &slot_of,
                llvm::DenseSet< llvm::Value * > &in_progress
            ) {
                auto known = slot_of.find(v);
                if (known != slot_of.end()) {
                    return known->second;
                }

                auto leaf = leaf_index.find(v);
                if (leaf != leaf_index.end()) {
                    // Probes hand a leaf any word; a narrow leaf only ever
                    // holds its own width of it, a leaf with known bits only
                    // ever holds a word with them, and the Expr says the same.
                    const uint32_t slot =
                        ApplyLeafBits(leaf->second, MaskToWidth(v, Emit(Op::kInput, leaf->second, 0)));
                    slot_of[v] = slot;
                    return slot;
                }

                if (auto *ci = llvm::dyn_cast< llvm::ConstantInt >(v)) {
                    const auto index = static_cast< uint32_t >(consts_.size());
                    consts_.push_back(LowWord(ci) & mask_);
                    const uint32_t slot = Emit(Op::kConst, index, 0);
                    slot_of[v]          = slot;
                    return slot;
                }

                if (!in_progress.insert(v).second) {
                    slot_of[v] = kZeroSlot;
                    return kZeroSlot;
                }

                const uint32_t slot =
                    LowerOperands(v, leaf_index, phi_redirects, slot_of, in_progress);
                slot_of[v] = slot;
                in_progress.erase(v);
                return slot;
            }

            uint32_t LowerOperands(
                llvm::Value *v, const llvm::DenseMap< llvm::Value *, uint32_t > &leaf_index,
                const llvm::DenseMap< llvm::Value *, llvm::Value * > &phi_redirects,
                llvm::DenseMap< llvm::Value *, uint32_t > &slot_of,
                llvm::DenseSet< llvm::Value * > &in_progress
            ) {
                auto lower = [&](llvm::Value *operand) {
                    return Lower(operand, leaf_index, phi_redirects, slot_of, in_progress);
                };

                auto redirect = phi_redirects.find(v);
                if (redirect != phi_redirects.end()) {
                    return lower(redirect->second);
                }

                auto *inst = llvm::cast< llvm::Instruction >(v);
                if (inst->getOpcode() == llvm::Instruction::ZExt
                    || inst->getOpcode() == llvm::Instruction::SExt)
                {
                    const uint32_t child = lower(inst->getOperand(0));
                    // A sign extension of a value held zero-extended is
                    // `(v ^ 2^(n-1)) - 2^(n-1)` (see `FitsTreeWidth`). Masking
                    // the child instead would leave the source's own bits and
                    // model a zero extension, disagreeing with the Expr the
                    // verifier builds. A node wider than the tree is a
                    // different question: it is only admitted when the source
                    // is at least as wide as the tree, and then the tree's bits
                    // are the source's own, so it passes through.
                    if (inst->getOpcode() == llvm::Instruction::SExt
                        && SignBitOfExtensionSource(inst, bits_) != 0)
                    {
                        const uint32_t sign = ConstSlot(SignBitOfExtensionSource(inst, bits_));
                        return MaskToWidth(v, Emit(Op::kSub, Emit(Op::kXor, child, sign), sign));
                    }
                    return Emit(Op::kMask, child, 0);
                }

                // A truncation keeps the low bits of a value held at a wider
                // width: a mask, at the width it narrows to.
                if (inst->getOpcode() == llvm::Instruction::Trunc) {
                    const uint32_t child = lower(inst->getOperand(0));
                    const auto width     = inst->getType()->getIntegerBitWidth();
                    return Emit(Op::kAnd, child, ConstSlot(Bitmask(width)));
                }

                if (inst->getOpcode() == llvm::Instruction::Select) {
                    const uint32_t cond = lower(inst->getOperand(0));
                    const uint32_t t    = lower(inst->getOperand(1));
                    const uint32_t e    = lower(inst->getOperand(2));
                    // An arm may be a raw input slot, so mask the chosen value
                    // rather than relying on a later op to do it.
                    return Emit(Op::kMask, Emit3(Op::kSelect, cond, t, e), 0);
                }

                if (auto *cmp = llvm::dyn_cast< llvm::ICmpInst >(inst)) {
                    return LowerCompare(*cmp, lower);
                }

                if (IsTransparentFreeze(inst)) {
                    return lower(inst->getOperand(0));
                }

                if (const auto *fsh = FunnelShiftOf(inst)) {
                    const auto [amount, width] = FunnelShiftAmount(*fsh);
                    const uint32_t a           = lower(fsh->getArgOperand(0));
                    const uint32_t b           = lower(fsh->getArgOperand(1));
                    const bool kLeft           = fsh->getIntrinsicID() == llvm::Intrinsic::fshl;
                    if (amount == 0) {
                        return kLeft ? a : b;
                    }
                    const uint64_t left  = kLeft ? amount : width - amount;
                    const uint64_t right = width - left;
                    const uint32_t high  = MaskToWidth(v, Emit(Op::kShl, a, ConstSlot(left)));
                    const uint32_t low   = Emit(Op::kLShr, b, ConstSlot(right));
                    return Emit(Op::kOr, high, low);
                }

                if (const auto *ctpop = CtPopOf(inst)) {
                    const uint32_t width  = ctpop->getType()->getIntegerBitWidth();
                    const uint32_t source = lower(ctpop->getArgOperand(0));
                    const bool all_same   = IsAllSameBits(ctpop->getArgOperand(0));
                    return Emit(all_same ? Op::kCtPop : Op::kCtPopParity, source, width);
                }

                // A reversal of bits as each bit that can be set moved to its
                // mirror position.
                if (const auto *reverse = BitReverseOf(inst)) {
                    const uint32_t width    = reverse->getType()->getIntegerBitWidth();
                    const uint32_t source   = lower(reverse->getArgOperand(0));
                    const uint64_t possible = PossibleBits(reverse->getArgOperand(0), width);
                    uint32_t result         = kZeroSlot;
                    bool first              = true;
                    for (uint32_t bit = 0; bit < width; ++bit) {
                        if (((possible >> bit) & 1) == 0) {
                            continue;
                        }
                        uint32_t one = bit == 0 ? source : Emit(Op::kLShr, source, ConstSlot(bit));
                        one          = Emit(Op::kAnd, one, ConstSlot(1));
                        if (width - 1 - bit != 0) {
                            one = Emit(Op::kShl, one, ConstSlot(width - 1 - bit));
                        }
                        result = first ? one : Emit(Op::kOr, result, one);
                        first  = false;
                    }
                    return result;
                }

                // The overflow of a signed subtraction: the sign, at the
                // operands' width, of `(a ^ b) & (a ^ (a - b))`; and beside it the
                // difference itself.
                if (const auto overflow = OverflowOf(inst)) {
                    const auto *operand = overflow->op->getArgOperand(0);
                    const uint32_t width = operand->getType()->getIntegerBitWidth();
                    const uint32_t a     = lower(overflow->op->getArgOperand(0));
                    const uint32_t b     = lower(overflow->op->getArgOperand(1));
                    const uint32_t diff  = Emit(Op::kAnd, Emit(Op::kSub, a, b), ConstSlot(Bitmask(width)));
                    if (overflow->index == 0) {
                        return diff;
                    }
                    const uint32_t test = Emit(Op::kAnd, Emit(Op::kXor, a, b), Emit(Op::kXor, a, diff));
                    return Emit(Op::kAnd, Emit(Op::kLShr, test, ConstSlot(width - 1)), ConstSlot(1));
                }

                // A byte swap, byte by byte: the operand held at its own width,
                // each byte selected where it is and or'd in where it goes.
                if (const auto *bswap = ByteSwapOf(inst)) {
                    const uint64_t bytes  = ByteSwapBytes(*bswap);
                    const uint32_t source = MaskToWidth(v, lower(bswap->getArgOperand(0)));
                    uint32_t result       = kZeroSlot;
                    for (uint64_t index = 0; index < bytes; ++index) {
                        const uint64_t from = index * 8;
                        const uint64_t to   = (bytes - 1 - index) * 8;
                        uint32_t byte = from == 0 ? source : Emit(Op::kLShr, source, ConstSlot(from));
                        byte          = Emit(Op::kAnd, byte, ConstSlot(0xFFULL));
                        if (to != 0) {
                            byte = Emit(Op::kShl, byte, ConstSlot(to));
                        }
                        result = index == 0 ? byte : Emit(Op::kOr, result, byte);
                    }
                    return result;
                }

                // A minimum or maximum as the choice it is: the comparison of
                // the two whole words, and the `select` over it.
                if (const auto *minmax = MinMaxOf(inst)) {
                    const uint32_t a = Emit(Op::kMask, lower(minmax->getArgOperand(0)), 0);
                    const uint32_t b = Emit(Op::kMask, lower(minmax->getArgOperand(1)), 0);
                    uint32_t cond    = kZeroSlot;
                    switch (MinMaxPredicate(*minmax)) { // NOLINT(hicpp-multiway-paths-covered)
                        case llvm::CmpInst::ICMP_SGT:
                            cond = Emit(Op::kCmpSlt, b, a);
                            break;
                        case llvm::CmpInst::ICMP_SLT:
                            cond = Emit(Op::kCmpSlt, a, b);
                            break;
                        case llvm::CmpInst::ICMP_UGT:
                            cond = Emit(Op::kCmpUlt, b, a);
                            break;
                        default:
                            cond = Emit(Op::kCmpUlt, a, b);
                            break;
                    }
                    return Emit(Op::kMask, Emit3(Op::kSelect, cond, a, b), 0);
                }

                // An absolute value as the choice it is: the negation on the sign
                // test, `x <s 0 ? 0 - x : x`.
                if (const auto *abs = AbsOf(inst)) {
                    const uint32_t a        = Emit(Op::kMask, lower(abs->getArgOperand(0)), 0);
                    const uint32_t negative = Emit(Op::kCmpSlt, a, kZeroSlot);
                    const uint32_t negated  = Emit(Op::kMask, Emit(Op::kSub, kZeroSlot, a), 0);
                    return Emit(Op::kMask, Emit3(Op::kSelect, negative, negated, a), 0);
                }

                // A saturating operation as the choice it is: the wrapped
                // result, or the bound, on the overflow test.
                if (const auto *saturating = SaturatingOf(inst)) {
                    const uint32_t a = Emit(Op::kMask, lower(saturating->getArgOperand(0)), 0);
                    const uint32_t b = Emit(Op::kMask, lower(saturating->getArgOperand(1)), 0);
                    switch (saturating->getIntrinsicID()) { // NOLINT(hicpp-multiway-paths-covered)
                        case llvm::Intrinsic::uadd_sat: {
                            const uint32_t sum = Emit(Op::kAdd, a, b);
                            return Emit3(Op::kSelect, Emit(Op::kCmpUlt, sum, a), ConstSlot(mask_), sum);
                        }
                        case llvm::Intrinsic::usub_sat:
                            return Emit3(Op::kSelect, Emit(Op::kCmpUlt, a, b), kZeroSlot, Emit(Op::kSub, a, b));
                        default: {
                            // Signed: the operation overflowed when the result's
                            // sign is not the one its operands' signs call for,
                            // and it is then clamped toward the first operand's
                            // sign - the largest value, plus one when negative.
                            const bool kAdd     = saturating->getIntrinsicID() == llvm::Intrinsic::sadd_sat;
                            const uint32_t wrap = Emit(kAdd ? Op::kAdd : Op::kSub, a, b);
                            const uint32_t test = kAdd
                                ? Emit(Op::kAnd, Emit(Op::kXor, wrap, a), Emit(Op::kXor, wrap, b))
                                : Emit(Op::kAnd, Emit(Op::kXor, a, b), Emit(Op::kXor, a, wrap));
                            const uint32_t overflow = Emit(Op::kCmpSlt, test, kZeroSlot);
                            const uint32_t bound =
                                Emit(Op::kAdd, ConstSlot(mask_ >> 1), Emit(Op::kCmpSlt, a, kZeroSlot));
                            return Emit3(Op::kSelect, overflow, bound, wrap);
                        }
                    }
                }

                // A `ptradd` is the addition it spells, over the indices (plus the
                // integer base when walking from an `inttoptr`).
                if (const auto *gep = ByteGepOf(inst)) {
                    const uint32_t index = lower(inst->getOperand(1));
                    if (ByteGepOf(inst->getOperand(0)) == nullptr) {
                        if (const auto *itp = ByteGepIntBase(gep)) {
                            return Emit(Op::kAdd, lower(itp->getOperand(0)), index);
                        }
                        return Emit(Op::kMask, index, 0);
                    }
                    return Emit(Op::kAdd, lower(inst->getOperand(0)), index);
                }

                const uint32_t lhs = lower(inst->getOperand(0));
                const uint32_t rhs = lower(inst->getOperand(1));

                // The ring operations and the left shift can carry into the
                // bits above a narrow node's width; the bitwise ones and the
                // logical right shift keep in-range operands in range.
                switch (inst->getOpcode()) {
                    case llvm::Instruction::Add:
                        return MaskToWidth(v, Emit(Op::kAdd, lhs, rhs));
                    case llvm::Instruction::Sub:
                        return MaskToWidth(v, Emit(Op::kSub, lhs, rhs));
                    case llvm::Instruction::Mul:
                        return MaskToWidth(v, Emit(Op::kMul, lhs, rhs));
                    case llvm::Instruction::And:
                        return Emit(Op::kAnd, lhs, rhs);
                    case llvm::Instruction::Or:
                        return Emit(Op::kOr, lhs, rhs);
                    case llvm::Instruction::Xor:
                        return Emit(Op::kXor, lhs, rhs);
                    case llvm::Instruction::LShr:
                        return Emit(Op::kLShr, lhs, rhs);
                    case llvm::Instruction::AShr: {
                        // The logical shift with the sign copied in
                        // (`AShrSignBit`). A shift the model has no expression
                        // for never reaches here: the collection kept it as a
                        // leaf.
                        const uint64_t sign = AShrSignBit(inst, bits_);
                        if (sign == 0) {
                            return kZeroSlot;
                        }
                        const uint32_t bit = ConstSlot(sign);
                        return MaskToWidth(
                            v, Emit(Op::kSub, Emit(Op::kXor, Emit(Op::kLShr, lhs, rhs), bit), bit)
                        );
                    }
                    case llvm::Instruction::Shl:
                        return MaskToWidth(v, Emit(Op::kShl, lhs, rhs));
                    default:
                        return kZeroSlot;
                }
            }

            uint32_t ConstSlot(uint64_t value) {
                const auto index = static_cast< uint32_t >(consts_.size());
                consts_.push_back(value & mask_);
                return Emit(Op::kConst, index, 0);
            }

            // Mask `slot` back to the width of `v` when that is narrower than
            // the tree; a node at the tree's width is already masked by its op.
            uint32_t MaskToWidth(const llvm::Value *v, uint32_t slot) {
                const uint32_t width = NarrowWidth(v, bits_);
                if (width == 0) {
                    return slot;
                }
                return Emit(Op::kAnd, slot, ConstSlot(Bitmask(width)));
            }

            // Clear the bits of leaf `index` known to be zero and set the ones
            // known to be one, as the Expr does for the same leaf.
            uint32_t ApplyLeafBits(uint32_t index, uint32_t slot) {
                if (index >= leaf_bits_.size()) {
                    return slot;
                }
                const auto &bits = leaf_bits_[index];
                if (bits.zero != 0) {
                    slot = Emit(Op::kAnd, slot, ConstSlot(~bits.zero & mask_));
                }
                if (bits.one != 0) {
                    slot = Emit(Op::kOr, slot, ConstSlot(bits.one & mask_));
                }
                return slot;
            }

            static constexpr uint32_t kZeroSlot = 0;

            std::vector< Node > nodes_;
            std::vector< uint64_t > consts_;
            std::vector< LeafBits > leaf_bits_;
            uint32_t root_ = kZeroSlot;
            uint64_t mask_ = UINT64_MAX;
            uint32_t bits_ = 64;
        };

        // `COBRA_DETECT_DEBUG=1`: why a root was not offered as a candidate.
        void DeclinedRoot(
            const llvm::Instruction &root, llvm::StringRef gate, size_t tree, size_t leaves
        ) {
            static const bool enabled = std::getenv("COBRA_DETECT_DEBUG") != nullptr;
            if (!enabled) {
                return;
            }
            llvm::errs() << "cobra: declined root" << root << ": " << gate << " (tree " << tree
                         << ", leaves " << leaves << ")\n";
        }

        // Whether `v` is piecewise-linear as a multiplier factor: a `select` between two
        // integer constants or a provably `{0, 1}` value (`zext i1`, `and x, 1`, or
        // `KnownBits` with all bits above bit 0 known zero). Multiplying by such a factor
        // is linear on each branch, not a general variable-by-variable polynomial.
        bool IsPiecewiseLinearFactor(
            const llvm::Value *v, const llvm::DataLayout &dl, const llvm::Instruction *ctx
        ) {
            if (const auto *sel = llvm::dyn_cast< llvm::SelectInst >(v)) {
                return llvm::isa< llvm::ConstantInt >(sel->getTrueValue())
                    && llvm::isa< llvm::ConstantInt >(sel->getFalseValue());
            }
            if (const auto *zext = llvm::dyn_cast< llvm::ZExtInst >(v);
                zext != nullptr && zext->getSrcTy()->isIntegerTy(1))
            {
                return true;
            }
            if (v->getType()->isIntegerTy() && v->getType()->getIntegerBitWidth() <= 64) {
                const llvm::KnownBits known = llvm::computeKnownBits(v, dl, 0, nullptr, ctx);
                const uint32_t w            = v->getType()->getIntegerBitWidth();
                if (w > 1 && known.Zero.countLeadingOnes() >= w - 1) {
                    return true;
                }
            }
            return false;
        }

        // The multiplications in the tree whose operands both depend on a
        // leaf: products of two variables, which a linear reading cannot hold.
        llvm::SmallVector< llvm::Instruction *, 4 > PolynomialMuls(
            llvm::Instruction *root, const llvm::DenseSet< llvm::Value * > &visited_tree,
            const llvm::DenseMap< llvm::Value *, llvm::Value * > &phi_redirects
        ) {
            llvm::DenseMap< llvm::Value *, bool > depends_on_var;

            std::function< bool(llvm::Value *) > check = [&](llvm::Value *v) -> bool {
                auto it = depends_on_var.find(v);
                if (it != depends_on_var.end()) {
                    return it->second;
                }

                if (llvm::isa< llvm::ConstantInt >(v)) {
                    depends_on_var[v] = false;
                    return false;
                }
                if (auto rit = phi_redirects.find(v);
                    rit != phi_redirects.end() && llvm::isa< llvm::ConstantInt >(rit->second))
                {
                    depends_on_var[v] = false;
                    return false;
                }

                auto *inst = llvm::dyn_cast< llvm::Instruction >(v);
                if (!inst || !visited_tree.contains(inst)) {
                    depends_on_var[v] = true;
                    return true;
                }

                // Every operand, a `select`'s false arm and a phi's later arms
                // included. Marked first, so a walk that came back here would
                // stop rather than recurse.
                depends_on_var[v] = true;
                bool dep          = false;
                const auto *call  = llvm::dyn_cast< llvm::CallBase >(inst);
                const unsigned count =
                    call != nullptr ? call->arg_size() : inst->getNumOperands();
                for (unsigned index = 0; index < count; ++index) {
                    dep = check(inst->getOperand(index)) || dep;
                }
                depends_on_var[v] = dep;
                return dep;
            };

            llvm::DenseSet< llvm::Value * > visited;
            std::queue< llvm::Value * > work;
            work.push(root);

            while (!work.empty()) {
                auto *v = work.front();
                work.pop();
                if (!visited.insert(v).second) {
                    continue;
                }
                if (auto rit = phi_redirects.find(v);
                    rit != phi_redirects.end() && llvm::isa< llvm::ConstantInt >(rit->second))
                {
                    continue;
                }
                check(v);
                if (auto *inst = llvm::dyn_cast< llvm::Instruction >(v)) {
                    if (visited_tree.contains(inst) != 0u) {
                        for (auto &op : inst->operands()) {
                            work.push(op.get());
                        }
                    }
                }
            }

            llvm::SmallVector< llvm::Instruction *, 4 > products;
            for (auto *v : visited) {
                auto *inst = llvm::dyn_cast< llvm::Instruction >(v);
                if (inst == nullptr) {
                    continue;
                }
                if (inst->getOpcode() != llvm::Instruction::Mul) {
                    continue;
                }
                if (visited_tree.contains(inst) == 0u) {
                    continue;
                }
                if (auto rit = phi_redirects.find(inst);
                    rit != phi_redirects.end() && llvm::isa< llvm::ConstantInt >(rit->second))
                {
                    continue;
                }
                const bool lhs_dep = depends_on_var.lookup(inst->getOperand(0));
                const bool rhs_dep = depends_on_var.lookup(inst->getOperand(1));
                if (lhs_dep && rhs_dep) {
                    const auto &dl = root->getModule()->getDataLayout();
                    if (!IsPiecewiseLinearFactor(inst->getOperand(0), dl, inst)
                        && !IsPiecewiseLinearFactor(inst->getOperand(1), dl, inst))
                    {
                        products.push_back(inst);
                    }
                }
            }
            return products;
        }

        // Logical negation of a 0/1 value. Expr::BitwiseNot is bitwise, so it
        // would map 1 to all-ones-but-the-low-bit rather than to 0.
        std::unique_ptr< Expr > LogicalNot(std::unique_ptr< Expr > cond) {
            return Expr::BitwiseXor(std::move(cond), Expr::Constant(1));
        }

        // Expr carries only equality, unsigned-less-than and signed-less-than.
        // The greater-than forms swap operands and the or-equal forms negate the
        // strict comparison with the operands swapped.
        std::unique_ptr< Expr > BuildComparison(
            llvm::CmpInst::Predicate pred, std::unique_ptr< Expr > lhs,
            std::unique_ptr< Expr > rhs
        ) {
            switch (pred) { // NOLINT(hicpp-multiway-paths-covered)
                case llvm::CmpInst::ICMP_EQ:
                    return Expr::CmpEq(std::move(lhs), std::move(rhs));
                case llvm::CmpInst::ICMP_NE:
                    return LogicalNot(Expr::CmpEq(std::move(lhs), std::move(rhs)));
                case llvm::CmpInst::ICMP_ULT:
                    return Expr::CmpUlt(std::move(lhs), std::move(rhs));
                case llvm::CmpInst::ICMP_UGT:
                    return Expr::CmpUlt(std::move(rhs), std::move(lhs));
                case llvm::CmpInst::ICMP_ULE:
                    return LogicalNot(Expr::CmpUlt(std::move(rhs), std::move(lhs)));
                case llvm::CmpInst::ICMP_UGE:
                    return LogicalNot(Expr::CmpUlt(std::move(lhs), std::move(rhs)));
                case llvm::CmpInst::ICMP_SLT:
                    return Expr::CmpSlt(std::move(lhs), std::move(rhs));
                case llvm::CmpInst::ICMP_SGT:
                    return Expr::CmpSlt(std::move(rhs), std::move(lhs));
                case llvm::CmpInst::ICMP_SLE:
                    return LogicalNot(Expr::CmpSlt(std::move(rhs), std::move(lhs)));
                case llvm::CmpInst::ICMP_SGE:
                    return LogicalNot(Expr::CmpSlt(std::move(lhs), std::move(rhs)));
                default:
                    return nullptr;
            }
        }

        // Removes a value from the in-progress path on the way back out, so a
        // node shared by sibling operands is still expanded for each of them.
        class PathScope
        {
          public:
            PathScope(llvm::DenseSet< llvm::Value * > &set, llvm::Value *key)
                : set_(set), key_(key) {}

            ~PathScope() { set_.erase(key_); }

            PathScope(const PathScope &)            = delete;
            PathScope &operator=(const PathScope &) = delete;
            PathScope(PathScope &&)                 = delete;
            PathScope &operator=(PathScope &&)      = delete;

          private:
            llvm::DenseSet< llvm::Value * > &set_;
            llvm::Value *key_;
        };

        // An Expr spells the operand graph out as a tree, so a value with two
        // readers appears twice in it and a chain of such values doubles at
        // every level. Past this many nodes the tree is nothing the solver
        // could use, and building it is what runs out of memory; the
        // candidate then carries no Expr, like one holding a select, and only
        // its signature is worked on.
        // Maximum expression-builder visits/nodes per candidate (prevents DAG-to-tree
        // blowup from producing multi-thousand-node Expr trees).
        constexpr size_t kMaxExprNodes = 2048;

        // A copy of `expr` charged to `budget`, or nothing when the budget
        // cannot pay for it. Lowering a `select`, a minimum or maximum, or a
        // byte swap writes an operand more than once, and a copy costs what the
        // original did: uncharged, a chain of k selects held 2^k nodes and one
        // of min/max 3^k, all inside a budget that only counted the IR visited.
        std::unique_ptr< Expr > ChargedClone(const Expr &expr, size_t &budget) {
            const size_t nodes = CountNodes(expr);
            if (nodes > budget) {
                budget = 0;
                return nullptr;
            }
            budget -= nodes;
            return CloneExpr(expr);
        }

        std::unique_ptr< Expr > BuildExprFromIRImpl(
            llvm::Value *v, const std::vector< llvm::Value * > &leaves,
            const llvm::DenseSet< llvm::Value * > &tree_set, uint64_t mask,
            const llvm::DenseMap< llvm::Value *, llvm::Value * > &phi_redirects,
            llvm::DenseSet< llvm::Value * > &in_progress, size_t &budget,
            const std::vector< LeafBits > &leaf_bits
        ) {
            if (budget == 0) {
                return nullptr;
            }
            --budget;

            // Following a transparent phi can lead back to a value already on
            // the current path, so the operand graph is not necessarily a tree.
            // TreeEvalPlan folds such a back edge to literal zero; do the same
            // here, because the Expr has to describe the function the evaluator
            // probes or verification would compare against a different original.
            if (!in_progress.insert(v).second) {
                return Expr::Constant(0);
            }
            const PathScope kPathScope{ in_progress, v };

            // Phi redirect: build from the chosen arm.
            auto pit = phi_redirects.find(v);
            if (pit != phi_redirects.end()) {
                return BuildExprFromIRImpl(
                    pit->second, leaves, tree_set, mask, phi_redirects, in_progress, budget, leaf_bits
                );
            }

            // Constant
            if (auto *ci = llvm::dyn_cast< llvm::ConstantInt >(v)) {
                return Expr::Constant(LowWord(ci) & mask);
            }

            const auto tree_width = static_cast< uint32_t >(std::popcount(mask));
            // The Expr must describe the same function the evaluator probes,
            // so a value narrower than the tree is masked exactly where the
            // plan masks it.
            const auto mask_to_width = [&](std::unique_ptr< Expr > expr) {
                const uint32_t width = NarrowWidth(v, tree_width);
                if (width == 0) {
                    return expr;
                }
                return Expr::BitwiseAnd(std::move(expr), Expr::Constant(Bitmask(width)));
            };

            // Leaf (variable), masked by what is known of its bits exactly as
            // the probe plan masks the input it hands the same leaf.
            auto leaf_it = std::find(leaves.begin(), leaves.end(), v);
            if (leaf_it != leaves.end()) {
                auto idx   = static_cast< uint32_t >(leaf_it - leaves.begin());
                auto leaf  = mask_to_width(Expr::Variable(idx));
                if (idx < leaf_bits.size()) {
                    const auto &bits = leaf_bits[idx];
                    if (bits.zero != 0) {
                        leaf = Expr::BitwiseAnd(std::move(leaf), Expr::Constant(~bits.zero & mask));
                    }
                    if (bits.one != 0) {
                        leaf = Expr::BitwiseOr(std::move(leaf), Expr::Constant(bits.one & mask));
                    }
                }
                return leaf;
            }

            auto *inst = llvm::dyn_cast< llvm::Instruction >(v);
            if (inst == nullptr || !tree_set.contains(inst)) {
                return nullptr;
            }

            // ZExt/SExt — pass through to inner operand
            if (inst->getOpcode() == llvm::Instruction::ZExt
                || inst->getOpcode() == llvm::Instruction::SExt)
            {
                auto child = BuildExprFromIRImpl(
                    inst->getOperand(0), leaves, tree_set, mask, phi_redirects, in_progress, budget, leaf_bits
                );
                if (child == nullptr) {
                    return nullptr;
                }
                // A sign extension is `(v ^ 2^(n-1)) - 2^(n-1)` on the
                // zero-extended value (see `FitsTreeWidth`); passing it
                // through unchanged would model a zero extension instead. A
                // node wider than the tree passes through, because it is only
                // admitted when its source covers the tree's bits.
                if (const uint64_t sign = SignBitOfExtensionSource(inst, tree_width);
                    inst->getOpcode() == llvm::Instruction::SExt && sign != 0)
                {
                    if (sign == 1) {
                        return Expr::Negate(std::move(child));
                    }
                    auto flipped = Expr::BitwiseXor(std::move(child), Expr::Constant(sign));
                    return mask_to_width(
                        Expr::Add(std::move(flipped), Expr::Constant((~sign + 1) & mask))
                    );
                }
                return child;
            }

            // Trunc keeps the low bits: a mask at the width it narrows to.
            if (inst->getOpcode() == llvm::Instruction::Trunc) {
                auto child = BuildExprFromIRImpl(
                    inst->getOperand(0), leaves, tree_set, mask, phi_redirects, in_progress, budget, leaf_bits
                );
                if (child == nullptr) {
                    return nullptr;
                }
                return Expr::BitwiseAnd(
                    std::move(child), Expr::Constant(Bitmask(inst->getType()->getIntegerBitWidth()))
                );
            }

            if (auto *cmp = llvm::dyn_cast< llvm::ICmpInst >(inst)) {
                const auto pred = cmp->getPredicate();
                // Lower pure single-bit mask tests (`(x & 2^k) ==/!= 0/2^k`) and 1-bit
                // equality tests directly into pure bitwise arithmetic so they stay
                // algebraically correlated with `x` and carry zero comparison barriers.
                if (pred == llvm::CmpInst::ICMP_EQ || pred == llvm::CmpInst::ICMP_NE) {
                    if (const auto *and_op = llvm::dyn_cast< llvm::BinaryOperator >(cmp->getOperand(0));
                        and_op != nullptr && and_op->getOpcode() == llvm::Instruction::And
                        && tree_set.contains(and_op))
                    {
                        const auto *m   = llvm::dyn_cast< llvm::ConstantInt >(and_op->getOperand(1));
                        const auto *rhs = llvm::dyn_cast< llvm::ConstantInt >(cmp->getOperand(1));
                        if (m != nullptr && rhs != nullptr && m->getValue().isPowerOf2()
                            && m->getBitWidth() <= 64
                            && (rhs->isZero() || rhs->getValue() == m->getValue()))
                        {
                            auto x = BuildExprFromIRImpl(
                                and_op->getOperand(0), leaves, tree_set, mask, phi_redirects,
                                in_progress, budget, leaf_bits
                            );
                            if (x == nullptr) {
                                return nullptr;
                            }
                            const uint64_t bit = m->getValue().countr_zero();
                            auto extracted = bit == 0 ? std::move(x) : Expr::LogicalShr(std::move(x), bit);
                            extracted      = Expr::BitwiseAnd(std::move(extracted), Expr::Constant(1));
                            const bool want_zero =
                                (pred == llvm::CmpInst::ICMP_EQ) == rhs->isZero();
                            return want_zero ? LogicalNot(std::move(extracted)) : std::move(extracted);
                        }
                    }
                    if (IsSyntacticallyZeroOrOne(cmp->getOperand(0))
                        && IsSyntacticallyZeroOrOne(cmp->getOperand(1)))
                    {
                        auto lhs = BuildExprFromIRImpl(
                            cmp->getOperand(0), leaves, tree_set, mask, phi_redirects, in_progress,
                            budget, leaf_bits
                        );
                        auto rhs = BuildExprFromIRImpl(
                            cmp->getOperand(1), leaves, tree_set, mask, phi_redirects, in_progress,
                            budget, leaf_bits
                        );
                        if (lhs == nullptr || rhs == nullptr) {
                            return nullptr;
                        }
                        auto diff = Expr::BitwiseXor(std::move(lhs), std::move(rhs));
                        return pred == llvm::CmpInst::ICMP_EQ ? LogicalNot(std::move(diff))
                                                              : std::move(diff);
                    }
                }
                auto lhs = BuildExprFromIRImpl(
                    cmp->getOperand(0), leaves, tree_set, mask, phi_redirects, in_progress, budget, leaf_bits
                );
                auto rhs = BuildExprFromIRImpl(
                    cmp->getOperand(1), leaves, tree_set, mask, phi_redirects, in_progress, budget, leaf_bits
                );
                if (lhs == nullptr || rhs == nullptr) {
                    return nullptr;
                }
                // As the probe plan reads it (`TreeEvalPlan::LowerCompare`).
                const uint32_t bw = static_cast< uint32_t >(llvm::countr_one(mask));
                if (const uint64_t sign = NarrowSignBit(*cmp, bw); sign != 0) {
                    const auto extend = [&](std::unique_ptr< Expr > operand) {
                        auto flipped = Expr::BitwiseXor(std::move(operand), Expr::Constant(sign));
                        return Expr::BitwiseAnd(
                            Expr::Add(std::move(flipped), Expr::Constant((~sign + 1) & mask)), Expr::Constant(mask)
                        );
                    };
                    lhs = extend(std::move(lhs));
                    rhs = extend(std::move(rhs));
                }
                return BuildComparison(cmp->getPredicate(), std::move(lhs), std::move(rhs));
            }

            if (inst->getOpcode() == llvm::Instruction::Select) {
                auto cond = BuildExprFromIRImpl(
                    inst->getOperand(0), leaves, tree_set, mask, phi_redirects, in_progress, budget, leaf_bits
                );
                auto then_arm = BuildExprFromIRImpl(
                    inst->getOperand(1), leaves, tree_set, mask, phi_redirects, in_progress, budget, leaf_bits
                );
                auto else_arm = BuildExprFromIRImpl(
                    inst->getOperand(2), leaves, tree_set, mask, phi_redirects, in_progress, budget, leaf_bits
                );
                if (cond == nullptr || then_arm == nullptr || else_arm == nullptr) {
                    return nullptr;
                }
                // select(c, A, B) == B ^ ((A ^ B) & -c), because a 0/1 condition
                // negates to all-ones or zero. Written in existing operators so
                // no pass has to handle a three-child node. The clone is taken
                // before `else_arm` is moved from, since argument evaluation
                // order is unspecified.
                auto else_copy = ChargedClone(*else_arm, budget);
                if (else_copy == nullptr) {
                    return nullptr;
                }
                auto diff   = Expr::BitwiseXor(std::move(then_arm), std::move(else_copy));
                auto masked = Expr::BitwiseAnd(std::move(diff), Expr::Negate(std::move(cond)));
                return Expr::BitwiseXor(std::move(else_arm), std::move(masked));
            }

            // LShr with constant shift amount
            if (inst->getOpcode() == llvm::Instruction::LShr) {
                auto *shift_amt = llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(1));
                if (shift_amt == nullptr) {
                    return nullptr;
                }
                auto child = BuildExprFromIRImpl(
                    inst->getOperand(0), leaves, tree_set, mask, phi_redirects, in_progress, budget, leaf_bits
                );
                if (child == nullptr) {
                    return nullptr;
                }
                return Expr::LogicalShr(std::move(child), shift_amt->getZExtValue());
            }

            // AShr with constant shift amount: the logical shift with the sign
            // copied into the bits it vacated (`AShrSignBit`), written with the
            // same two's complement the sign extension above uses.
            if (inst->getOpcode() == llvm::Instruction::AShr) {
                const uint64_t sign = AShrSignBit(inst, tree_width);
                const auto *shift_amt = llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(1));
                if (sign == 0 || shift_amt == nullptr) {
                    return nullptr;
                }
                auto child = BuildExprFromIRImpl(
                    inst->getOperand(0), leaves, tree_set, mask, phi_redirects, in_progress,
                    budget, leaf_bits
                );
                if (child == nullptr) {
                    return nullptr;
                }
                auto shifted =
                    Expr::LogicalShr(std::move(child), shift_amt->getZExtValue());
                auto flipped = Expr::BitwiseXor(std::move(shifted), Expr::Constant(sign));
                return mask_to_width(
                    Expr::Add(std::move(flipped), Expr::Constant((~sign + 1) & mask))
                );
            }

            // Shl with constant shift amount
            if (inst->getOpcode() == llvm::Instruction::Shl) {
                auto *shift_amt = llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(1));
                if (shift_amt == nullptr) {
                    return nullptr;
                }
                auto child = BuildExprFromIRImpl(
                    inst->getOperand(0), leaves, tree_set, mask, phi_redirects, in_progress, budget, leaf_bits
                );
                if (child == nullptr) {
                    return nullptr;
                }
                // `shl` by the width or more is poison; 0 refines it and keeps
                // the C++ shift defined.
                const uint64_t amount  = shift_amt->getValue().getLimitedValue(64);
                uint64_t mul_val       = amount >= 64 ? 0 : 1ULL << amount;
                return mask_to_width(Expr::Mul(std::move(child), Expr::Constant(mul_val)));
            }

            // A freeze is the identity on a defined operand, and the model
            // only ever hands it defined operands.
            if (IsTransparentFreeze(inst)) {
                return BuildExprFromIRImpl(
                    inst->getOperand(0), leaves, tree_set, mask, phi_redirects, in_progress,
                    budget, leaf_bits
                );
            }

            // A funnel shift by a constant: the high part shifted up, masked to
            // the width, or'd with the low part shifted down.
            if (const auto *fsh = FunnelShiftOf(inst)) {
                const auto [amount, width] = FunnelShiftAmount(*fsh);
                const bool kLeft           = fsh->getIntrinsicID() == llvm::Intrinsic::fshl;
                auto a                     = BuildExprFromIRImpl(
                    fsh->getArgOperand(0), leaves, tree_set, mask, phi_redirects, in_progress, budget, leaf_bits
                );
                auto b = BuildExprFromIRImpl(
                    fsh->getArgOperand(1), leaves, tree_set, mask, phi_redirects, in_progress, budget, leaf_bits
                );
                if (a == nullptr || b == nullptr) {
                    return nullptr;
                }
                if (amount == 0) {
                    return kLeft ? std::move(a) : std::move(b);
                }
                const uint64_t left  = kLeft ? amount : width - amount;
                const uint64_t right = width - left;
                auto high = mask_to_width(Expr::Mul(std::move(a), Expr::Constant(1ULL << left)));
                auto low  = Expr::LogicalShr(std::move(b), right);
                return Expr::BitwiseOr(std::move(high), std::move(low));
            }

            if (const auto *ctpop = CtPopOf(inst)) {
                const uint32_t width = ctpop->getType()->getIntegerBitWidth();
                auto source          = BuildExprFromIRImpl(
                    ctpop->getArgOperand(0), leaves, tree_set, mask, phi_redirects, in_progress,
                    budget, leaf_bits
                );
                if (source == nullptr) {
                    return nullptr;
                }
                if (IsAllSameBits(ctpop->getArgOperand(0))) {
                    return Expr::Mul(
                        Expr::Constant(width),
                        Expr::BitwiseAnd(std::move(source), Expr::Constant(1))
                    );
                }
                // Parity-only `ctpop.i8`: exact GF(2) bit-XOR parity of all 8 bits.
                std::unique_ptr< Expr > parity;
                for (uint32_t bit = 0; bit < width; ++bit) {
                    if (budget == 0) {
                        return nullptr;
                    }
                    --budget;
                    auto one = bit + 1 == width ? std::move(source) : ChargedClone(*source, budget);
                    if (one == nullptr) {
                        return nullptr;
                    }
                    if (bit != 0) {
                        one = Expr::LogicalShr(std::move(one), bit);
                    }
                    parity = parity == nullptr ? std::move(one)
                                               : Expr::BitwiseXor(std::move(parity), std::move(one));
                }
                return Expr::BitwiseAnd(std::move(parity), Expr::Constant(1));
            }

            // A reversal of bits as each bit that can be set moved to its mirror
            // position: one copy of the operand per bit read, each charged to the
            // node budget.
            if (const auto *reverse = BitReverseOf(inst)) {
                const uint32_t width    = reverse->getType()->getIntegerBitWidth();
                const uint64_t possible = PossibleBits(reverse->getArgOperand(0), width);
                auto source             = BuildExprFromIRImpl(
                    reverse->getArgOperand(0), leaves, tree_set, mask, phi_redirects, in_progress, budget,
                    leaf_bits
                );
                if (source == nullptr) {
                    return nullptr;
                }
                std::unique_ptr< Expr > result;
                for (uint32_t bit = 0; bit < width; ++bit) {
                    if (((possible >> bit) & 1) == 0) {
                        continue;
                    }
                    if (budget == 0) {
                        return nullptr;
                    }
                    --budget;
                    auto one = ChargedClone(*source, budget);
                    if (one == nullptr) {
                        return nullptr;
                    }
                    if (bit != 0) {
                        one = Expr::LogicalShr(std::move(one), bit);
                    }
                    one = Expr::BitwiseAnd(std::move(one), Expr::Constant(1));
                    if (width - 1 - bit != 0) {
                        one = Expr::Mul(std::move(one), Expr::Constant(uint64_t{ 1 } << (width - 1 - bit)));
                    }
                    result = result == nullptr ? std::move(one) : Expr::BitwiseOr(std::move(result), std::move(one));
                }
                return result != nullptr ? std::move(result) : Expr::Constant(0);
            }

            // The overflow of a signed subtraction, `((a ^ b) & (a ^ d)) >> (w - 1)`
            // over the difference `d` at the operands' width `w`; and `d` itself.
            if (const auto overflow = OverflowOf(inst)) {
                const uint32_t width = overflow->op->getArgOperand(0)->getType()->getIntegerBitWidth();
                auto a               = BuildExprFromIRImpl(
                    overflow->op->getArgOperand(0), leaves, tree_set, mask, phi_redirects, in_progress, budget,
                    leaf_bits
                );
                auto b = BuildExprFromIRImpl(
                    overflow->op->getArgOperand(1), leaves, tree_set, mask, phi_redirects, in_progress, budget,
                    leaf_bits
                );
                if (a == nullptr || b == nullptr) {
                    return nullptr;
                }
                const auto width_mask = [&](std::unique_ptr< Expr > expr) {
                    return width >= 64 ? std::move(expr)
                                       : Expr::BitwiseAnd(std::move(expr), Expr::Constant(Bitmask(width)));
                };
                if (overflow->index == 0) {
                    return width_mask(Expr::Add(std::move(a), Expr::Negate(std::move(b))));
                }
                auto a_test = ChargedClone(*a, budget);
                auto a_diff = a_test != nullptr ? ChargedClone(*a, budget) : nullptr;
                auto b_diff = a_diff != nullptr ? ChargedClone(*b, budget) : nullptr;
                if (b_diff == nullptr) {
                    return nullptr;
                }
                auto diff = width_mask(Expr::Add(std::move(a_diff), Expr::Negate(std::move(b_diff))));
                auto test = Expr::BitwiseAnd(
                    Expr::BitwiseXor(std::move(a), std::move(b)), Expr::BitwiseXor(std::move(a_test), std::move(diff))
                );
                return Expr::BitwiseAnd(Expr::LogicalShr(std::move(test), width - 1), Expr::Constant(1));
            }

            // A byte swap, byte by byte. The operand appears once per byte, so a
            // wide swap over a large subtree is what the node budget is for: at
            // eight bytes this is eight copies of whatever it permutes, and past
            // the budget the value stays a leaf rather than a tree nothing can
            // use.
            if (const auto *bswap = ByteSwapOf(inst)) {
                const uint64_t bytes = ByteSwapBytes(*bswap);
                auto source          = BuildExprFromIRImpl(
                    bswap->getArgOperand(0), leaves, tree_set, mask, phi_redirects, in_progress,
                    budget, leaf_bits
                );
                if (source == nullptr) {
                    return nullptr;
                }
                std::unique_ptr< Expr > result;
                for (uint64_t index = 0; index < bytes; ++index) {
                    if (budget == 0) {
                        return nullptr;
                    }
                    --budget;
                    const uint64_t from = index * 8;
                    const uint64_t to   = (bytes - 1 - index) * 8;
                    auto byte           = ChargedClone(*source, budget);
                    if (byte == nullptr) {
                        return nullptr;
                    }
                    if (from != 0) {
                        byte = Expr::LogicalShr(std::move(byte), from);
                    }
                    byte = Expr::BitwiseAnd(std::move(byte), Expr::Constant(0xFFULL));
                    if (to != 0) {
                        byte = Expr::Mul(std::move(byte), Expr::Constant(1ULL << to));
                    }
                    result = result == nullptr ? std::move(byte)
                                               : Expr::BitwiseOr(std::move(result), std::move(byte));
                }
                return result;
            }

            // A minimum or maximum: the comparison of the two whole words, and
            // the `select` over it, written the way the `select` case writes one.
            if (const auto *minmax = MinMaxOf(inst)) {
                auto a = BuildExprFromIRImpl(
                    minmax->getArgOperand(0), leaves, tree_set, mask, phi_redirects, in_progress,
                    budget, leaf_bits
                );
                auto b = BuildExprFromIRImpl(
                    minmax->getArgOperand(1), leaves, tree_set, mask, phi_redirects, in_progress,
                    budget, leaf_bits
                );
                if (a == nullptr || b == nullptr) {
                    return nullptr;
                }
                auto a_copy = ChargedClone(*a, budget);
                auto b_copy = a_copy != nullptr ? ChargedClone(*b, budget) : nullptr;
                auto b_again = b_copy != nullptr ? ChargedClone(*b, budget) : nullptr;
                if (b_again == nullptr) {
                    return nullptr;
                }
                auto cond = BuildComparison(
                    MinMaxPredicate(*minmax), std::move(a_copy), std::move(b_copy)
                );
                if (cond == nullptr) {
                    return nullptr;
                }
                // `select(c, A, B) == B ^ ((A ^ B) & -c)`, as above.
                auto diff   = Expr::BitwiseXor(std::move(a), std::move(b_again));
                auto masked = Expr::BitwiseAnd(std::move(diff), Expr::Negate(std::move(cond)));
                return Expr::BitwiseXor(std::move(b), std::move(masked));
            }

            // An absolute value: `x <s 0 ? 0 - x : x`, written the way the
            // minimum's `select` is.
            if (const auto *abs = AbsOf(inst)) {
                auto a = BuildExprFromIRImpl(
                    abs->getArgOperand(0), leaves, tree_set, mask, phi_redirects, in_progress, budget,
                    leaf_bits
                );
                if (a == nullptr) {
                    return nullptr;
                }
                auto tested  = ChargedClone(*a, budget);
                auto negated = tested != nullptr ? ChargedClone(*a, budget) : nullptr;
                auto kept    = negated != nullptr ? ChargedClone(*a, budget) : nullptr;
                if (kept == nullptr) {
                    return nullptr;
                }
                auto cond = BuildComparison(llvm::CmpInst::ICMP_SLT, std::move(tested), Expr::Constant(0));
                if (cond == nullptr) {
                    return nullptr;
                }
                negated = Expr::Negate(std::move(negated));
                // `select(c, A, B) == B ^ ((A ^ B) & -c)`, as above.
                auto diff   = Expr::BitwiseXor(std::move(negated), std::move(kept));
                auto masked = Expr::BitwiseAnd(std::move(diff), Expr::Negate(std::move(cond)));
                return Expr::BitwiseXor(std::move(a), std::move(masked));
            }

            // A saturating operation: the wrapped result, and the bound it is
            // clamped to on the overflow test, chosen the way a `select` is.
            if (const auto *saturating = SaturatingOf(inst)) {
                auto a = BuildExprFromIRImpl(
                    saturating->getArgOperand(0), leaves, tree_set, mask, phi_redirects, in_progress,
                    budget, leaf_bits
                );
                auto b = BuildExprFromIRImpl(
                    saturating->getArgOperand(1), leaves, tree_set, mask, phi_redirects, in_progress,
                    budget, leaf_bits
                );
                if (a == nullptr || b == nullptr) {
                    return nullptr;
                }
                // Every copy is charged; one the budget cannot pay for leaves
                // the value a leaf.
                bool paid       = true;
                const auto copy = [&](const std::unique_ptr< Expr > &expr) {
                    auto clone = paid ? ChargedClone(*expr, budget) : nullptr;
                    paid       = clone != nullptr;
                    return clone;
                };
                const uint64_t all = Bitmask(saturating->getType()->getIntegerBitWidth());
                switch (saturating->getIntrinsicID()) { // NOLINT(hicpp-multiway-paths-covered)
                    case llvm::Intrinsic::uadd_sat: {
                        // `s | -(s <u a)`: all ones on a carry.
                        auto a_copy = copy(a);
                        auto s      = Expr::Add(std::move(a), std::move(b));
                        auto s_copy = copy(s);
                        if (!paid) {
                            return nullptr;
                        }
                        auto carry = Expr::CmpUlt(std::move(s_copy), std::move(a_copy));
                        return Expr::BitwiseOr(std::move(s), Expr::Negate(std::move(carry)));
                    }
                    case llvm::Intrinsic::usub_sat: {
                        // `(a - b) & ((a <u b) - 1)`: zero on a borrow.
                        auto a_copy = copy(a);
                        auto b_copy = copy(b);
                        if (!paid) {
                            return nullptr;
                        }
                        auto borrow = Expr::CmpUlt(std::move(a_copy), std::move(b_copy));
                        auto d      = Expr::Add(std::move(a), Expr::Negate(std::move(b)));
                        return Expr::BitwiseAnd(std::move(d), Expr::Add(std::move(borrow), Expr::Constant(all)));
                    }
                    default: {
                        // Signed: overflowed when the result's sign is not the
                        // one the operands' signs call for - `(r ^ a) & (r ^ b)`
                        // for a sum, `(a ^ b) & (a ^ r)` for a difference, is
                        // negative - and clamped toward the first operand's
                        // sign: the largest value, plus one when it is negative.
                        const bool kAdd = saturating->getIntrinsicID() == llvm::Intrinsic::sadd_sat;
                        auto a_test     = copy(a);
                        auto a_sign     = copy(a);
                        auto b_test     = copy(b);
                        auto r          = kAdd ? Expr::Add(std::move(a), std::move(b))
                                               : Expr::Add(std::move(a), Expr::Negate(std::move(b)));
                        auto r_test     = copy(r);
                        auto r_pick     = copy(r);
                        // The second operand of the test: `r ^ b` for a sum,
                        // `a ^ b` for a difference.
                        auto other = kAdd ? copy(r) : copy(a_test);
                        if (!paid) {
                            return nullptr;
                        }
                        auto test = kAdd
                            ? Expr::BitwiseAnd(
                                  Expr::BitwiseXor(std::move(r_test), std::move(a_test)),
                                  Expr::BitwiseXor(std::move(other), std::move(b_test))
                              )
                            : Expr::BitwiseAnd(
                                  Expr::BitwiseXor(std::move(other), std::move(b_test)),
                                  Expr::BitwiseXor(std::move(a_test), std::move(r_test))
                              );
                        auto overflow = Expr::CmpSlt(std::move(test), Expr::Constant(0));
                        auto bound    = Expr::Add(
                            Expr::Constant(all >> 1), Expr::CmpSlt(std::move(a_sign), Expr::Constant(0))
                        );
                        // `select(o, bound, r) == r ^ ((bound ^ r) & -o)`.
                        auto masked = Expr::BitwiseAnd(
                            Expr::BitwiseXor(std::move(bound), std::move(r_pick)), Expr::Negate(std::move(overflow))
                        );
                        return Expr::BitwiseXor(std::move(r), std::move(masked));
                    }
                }
            }

            // A `ptradd`, read as the addition of its indices (plus its integer
            // base when walking from an `inttoptr`).
            if (const auto *gep = ByteGepOf(inst)) {
                auto index = BuildExprFromIRImpl(
                    inst->getOperand(1), leaves, tree_set, mask, phi_redirects, in_progress,
                    budget, leaf_bits
                );
                if (index == nullptr) {
                    return nullptr;
                }
                if (ByteGepOf(inst->getOperand(0)) == nullptr) {
                    if (const auto *itp = ByteGepIntBase(gep)) {
                        auto base = BuildExprFromIRImpl(
                            itp->getOperand(0), leaves, tree_set, mask, phi_redirects, in_progress,
                            budget, leaf_bits
                        );
                        if (base == nullptr) {
                            return nullptr;
                        }
                        return mask_to_width(Expr::Add(std::move(base), std::move(index)));
                    }
                    return mask_to_width(std::move(index));
                }
                auto below = BuildExprFromIRImpl(
                    inst->getOperand(0), leaves, tree_set, mask, phi_redirects, in_progress,
                    budget, leaf_bits
                );
                if (below == nullptr) {
                    return nullptr;
                }
                return mask_to_width(Expr::Add(std::move(below), std::move(index)));
            }

            // Normalize exact RCR-1 half-adder / half-subtractor carry-select idioms at
            // IR lowering time:
            //   `lshr(add(a, b), 1) {|,^,+} select(carry(a, b), MSB, 0)`
            //     == `(a & b) + lshr(a ^ b, 1)`
            //   `lshr(sub(a, b), 1) {|,^,+} select(borrow(a, b), MSB, 0)`
            //     == `lshr(a ^ b, 1) - (~a & b)`
            // Eliminates 64-bit `icmp`/`select` duplication on construction and avoids
            // SMT solver timeouts on RCR-1 trees.
            if (inst->getOpcode() == llvm::Instruction::Or
                || inst->getOpcode() == llvm::Instruction::Xor
                || inst->getOpcode() == llvm::Instruction::Add)
            {
                const uint32_t op_w = inst->getType()->getIntegerBitWidth();
                if (op_w >= 2 && op_w <= tree_width) {
                    const uint64_t op_msb  = uint64_t{ 1 } << (op_w - 1);
                    const uint64_t op_mask = Bitmask(op_w);
                    auto match_carry_cond = [&](llvm::Value *carry_v)
                        -> std::pair< const llvm::ICmpInst *, bool > {
                        auto *ci_inst = llvm::dyn_cast< llvm::Instruction >(carry_v);
                        if (ci_inst == nullptr || !tree_set.contains(ci_inst)
                            || phi_redirects.contains(ci_inst))
                        {
                            return { nullptr, false };
                        }
                        if (auto *sel = llvm::dyn_cast< llvm::SelectInst >(ci_inst)) {
                            auto *ct = llvm::dyn_cast< llvm::ConstantInt >(sel->getTrueValue());
                            auto *cf = llvm::dyn_cast< llvm::ConstantInt >(sel->getFalseValue());
                            auto *ic = llvm::dyn_cast< llvm::ICmpInst >(sel->getCondition());
                            if (ct != nullptr && cf != nullptr && ic != nullptr
                                && tree_set.contains(ic) && !phi_redirects.contains(ic))
                            {
                                const uint64_t tv = LowWord(ct) & op_mask;
                                const uint64_t fv = LowWord(cf) & op_mask;
                                if (tv == op_msb && fv == 0) { return { ic, false }; }
                                if (tv == 0 && fv == op_msb) { return { ic, true }; }
                            }
                        } else if (ci_inst->getOpcode() == llvm::Instruction::Shl) {
                            if (auto *sh_c = llvm::dyn_cast< llvm::ConstantInt >(ci_inst->getOperand(1));
                                sh_c != nullptr && sh_c->getValue().getLimitedValue(64) == op_w - 1)
                            {
                                if (auto *zext = llvm::dyn_cast< llvm::ZExtInst >(ci_inst->getOperand(0));
                                    zext != nullptr && tree_set.contains(zext)
                                    && !phi_redirects.contains(zext))
                                {
                                    if (auto *ic = llvm::dyn_cast< llvm::ICmpInst >(zext->getOperand(0));
                                        ic != nullptr && tree_set.contains(ic)
                                        && !phi_redirects.contains(ic))
                                    {
                                        return { ic, false };
                                    }
                                }
                            }
                        }
                        return { nullptr, false };
                    };
                    auto is_not_of_val = [&](llvm::Value *n, llvm::Value *target) -> bool {
                        auto *bo = llvm::dyn_cast< llvm::BinaryOperator >(n);
                        if (bo == nullptr || bo->getOpcode() != llvm::Instruction::Xor) {
                            return false;
                        }
                        auto *c0 = llvm::dyn_cast< llvm::ConstantInt >(bo->getOperand(0));
                        auto *c1 = llvm::dyn_cast< llvm::ConstantInt >(bo->getOperand(1));
                        return (c1 != nullptr && c1->isAllOnesValue() && bo->getOperand(0) == target)
                            || (c0 != nullptr && c0->isAllOnesValue() && bo->getOperand(1) == target);
                    };
                    for (unsigned side = 0; side < 2; ++side) {
                        auto *sh = llvm::dyn_cast< llvm::BinaryOperator >(inst->getOperand(side));
                        if (sh == nullptr || sh->getOpcode() != llvm::Instruction::LShr
                            || !tree_set.contains(sh) || phi_redirects.contains(sh))
                        {
                            continue;
                        }
                        auto *sh_c = llvm::dyn_cast< llvm::ConstantInt >(sh->getOperand(1));
                        if (sh_c == nullptr || sh_c->getValue().getLimitedValue(64) != 1) {
                            continue;
                        }
                        auto *sum = llvm::dyn_cast< llvm::BinaryOperator >(sh->getOperand(0));
                        if (sum == nullptr
                            || (sum->getOpcode() != llvm::Instruction::Add
                                && sum->getOpcode() != llvm::Instruction::Sub)
                            || !tree_set.contains(sum) || phi_redirects.contains(sum)
                            || sum->getType()->getIntegerBitWidth() != op_w)
                        {
                            continue;
                        }
                        auto [ic, inv] = match_carry_cond(inst->getOperand(1 - side));
                        if (ic == nullptr || !ic->getOperand(0)->getType()->isIntegerTy(op_w)) {
                            continue;
                        }
                        auto pred = inv ? llvm::CmpInst::getInversePredicate(ic->getPredicate())
                                        : ic->getPredicate();
                        llvm::Value *cl = ic->getOperand(0);
                        llvm::Value *cr = ic->getOperand(1);
                        if (pred == llvm::CmpInst::ICMP_UGT) {
                            pred = llvm::CmpInst::ICMP_ULT;
                            std::swap(cl, cr);
                        } else if (pred == llvm::CmpInst::ICMP_ULE) {
                            pred = llvm::CmpInst::ICMP_UGE;
                            std::swap(cl, cr);
                        }
                        llvm::Value *a = sum->getOperand(0);
                        llvm::Value *b = sum->getOperand(1);
                        bool matched = false;
                        if (sum->getOpcode() == llvm::Instruction::Add) {
                            if (pred == llvm::CmpInst::ICMP_ULT) {
                                if ((cl == sum && (cr == a || cr == b))
                                    || (is_not_of_val(cl, b) && cr == a)
                                    || (is_not_of_val(cl, a) && cr == b))
                                {
                                    matched = true;
                                } else {
                                    for (int s2 = 0; s2 < 2; ++s2) {
                                        auto *cv_i = llvm::dyn_cast< llvm::ConstantInt >(s2 == 0 ? b : a);
                                        llvm::Value *vv = s2 == 0 ? a : b;
                                        auto *cl_i = llvm::dyn_cast< llvm::ConstantInt >(cl);
                                        if (cv_i != nullptr && cl_i != nullptr && cr == vv) {
                                            const uint64_t cv = LowWord(cv_i) & op_mask;
                                            if (cv != 0 && (LowWord(cl_i) & op_mask) == ((~cv) & op_mask)) {
                                                matched = true;
                                                break;
                                            }
                                        }
                                    }
                                }
                            } else if (pred == llvm::CmpInst::ICMP_UGE) {
                                for (int s2 = 0; s2 < 2; ++s2) {
                                    auto *cv_i = llvm::dyn_cast< llvm::ConstantInt >(s2 == 0 ? b : a);
                                    llvm::Value *vv = s2 == 0 ? a : b;
                                    auto *cr_i = llvm::dyn_cast< llvm::ConstantInt >(cr);
                                    if (cv_i != nullptr && cr_i != nullptr && cl == vv) {
                                        const uint64_t cv = LowWord(cv_i) & op_mask;
                                        if (cv != 0 && (LowWord(cr_i) & op_mask) == ((~cv + 1) & op_mask)) {
                                            matched = true;
                                            break;
                                        }
                                    }
                                }
                            }
                            if (matched) {
                                auto ae = BuildExprFromIRImpl(
                                    a, leaves, tree_set, mask, phi_redirects, in_progress, budget, leaf_bits
                                );
                                auto be = BuildExprFromIRImpl(
                                    b, leaves, tree_set, mask, phi_redirects, in_progress, budget, leaf_bits
                                );
                                if (ae == nullptr || be == nullptr) {
                                    return nullptr;
                                }
                                auto xr = Expr::LogicalShr(
                                    Expr::BitwiseXor(CloneExpr(*ae), CloneExpr(*be)), 1
                                );
                                return mask_to_width(
                                    Expr::Add(Expr::BitwiseAnd(std::move(ae), std::move(be)), std::move(xr))
                                );
                            }
                        } else {
                            // `sub(a, b)` borrow: `a <u b` (normalized from `ugt` too).
                            if (pred == llvm::CmpInst::ICMP_ULT && cl == a && cr == b) {
                                auto ae = BuildExprFromIRImpl(
                                    a, leaves, tree_set, mask, phi_redirects, in_progress, budget, leaf_bits
                                );
                                auto be = BuildExprFromIRImpl(
                                    b, leaves, tree_set, mask, phi_redirects, in_progress, budget, leaf_bits
                                );
                                if (ae == nullptr || be == nullptr) {
                                    return nullptr;
                                }
                                auto xr = Expr::LogicalShr(
                                    Expr::BitwiseXor(CloneExpr(*ae), CloneExpr(*be)), 1
                                );
                                auto not_a = op_w == tree_width
                                    ? Expr::BitwiseNot(std::move(ae))
                                    : Expr::BitwiseXor(std::move(ae), Expr::Constant(op_mask));
                                return mask_to_width(
                                    Expr::Add(
                                        std::move(xr),
                                        Expr::Negate(Expr::BitwiseAnd(std::move(not_a), std::move(be)))
                                    )
                                );
                            }
                        }
                    }
                }
            }

            // Binary operations
            auto lhs = BuildExprFromIRImpl(
                inst->getOperand(0), leaves, tree_set, mask, phi_redirects, in_progress, budget, leaf_bits
            );
            auto rhs = BuildExprFromIRImpl(
                inst->getOperand(1), leaves, tree_set, mask, phi_redirects, in_progress, budget, leaf_bits
            );
            if (lhs == nullptr || rhs == nullptr) {
                return nullptr;
            }

            switch (inst->getOpcode()) {
                case llvm::Instruction::Add:
                    return mask_to_width(Expr::Add(std::move(lhs), std::move(rhs)));
                case llvm::Instruction::Sub:
                    return mask_to_width(
                        Expr::Add(std::move(lhs), Expr::Negate(std::move(rhs)))
                    );
                case llvm::Instruction::Mul:
                    return mask_to_width(Expr::Mul(std::move(lhs), std::move(rhs)));
                case llvm::Instruction::And:
                    return Expr::BitwiseAnd(std::move(lhs), std::move(rhs));
                case llvm::Instruction::Or:
                    return Expr::BitwiseOr(std::move(lhs), std::move(rhs));
                case llvm::Instruction::Xor: {
                    // Detect NOT: xor %x, -1. Only at the tree's width: a NOT
                    // there sets every bit, whereas a narrower all-ones
                    // constant is the mask of its own width and stays an xor.
                    if (NarrowWidth(v, tree_width) == 0) {
                        if (auto *ci =
                                llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(1))) {
                            if (ci->isAllOnesValue()) {
                                return Expr::BitwiseNot(std::move(lhs));
                            }
                        }
                        if (auto *ci =
                                llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(0))) {
                            if (ci->isAllOnesValue()) {
                                return Expr::BitwiseNot(std::move(rhs));
                            }
                        }
                    }
                    return Expr::BitwiseXor(std::move(lhs), std::move(rhs));
                }
                default:
                    return nullptr;
            }
        }

        std::unique_ptr< Expr > BuildExprFromIR(
            llvm::Value *v, const std::vector< llvm::Value * > &leaves,
            const llvm::DenseSet< llvm::Value * > &tree_set, uint64_t mask,
            const llvm::DenseMap< llvm::Value *, llvm::Value * > &phi_redirects,
            const std::vector< LeafBits > &leaf_bits = {}
        ) {
            llvm::DenseSet< llvm::Value * > in_progress;
            size_t budget = kMaxExprNodes;
            return BuildExprFromIRImpl(
                v, leaves, tree_set, mask, phi_redirects, in_progress, budget, leaf_bits
            );
        }

        // What became of the transparent phis the collection checked
        // (`VerifyPhiArms`), for the report.
        std::atomic< uint64_t > phi_arms_checked{ 0 };
        std::atomic< uint64_t > phi_arms_exact_accept{ 0 };
        std::atomic< uint64_t > phi_arms_leaf_unavailable{ 0 };

        // Whether `a` and `b` compute the same value: the very same value, or
        // the same operation - opcode, types, predicate, callee and attributes,
        // as `isSameOperationAs` compares them - over operands that are in turn
        // the same computation. Equal for every input by construction, which a
        // probe is not: arms that differ only where an `icmp eq` or a `select`
        // flips agree on almost every random input.
        //
        // A phi is only ever the same as itself, and nothing that touches
        // memory is followed, since the same load on two paths can read two
        // different things. Bounded: past `budget` pairs the answer is no.
        // For one transparent phi: per value of the followed arm, the arms whose
        // computation reaches it as the very same value (see `SameComputation`).
        using ArmIdentity = llvm::DenseMap< llvm::Value *, llvm::SmallBitVector >;

        bool SameComputation(
            llvm::Value *a, llvm::Value *b,
            llvm::DenseSet< std::pair< llvm::Value *, llvm::Value * > > &proven, unsigned &budget,
            ArmIdentity &identity, unsigned arm, unsigned arms
        ) {
            if (a == b) {
                auto &bits = identity[b];
                if (bits.size() != arms) {
                    bits.resize(arms);
                }
                bits.set(arm);
                return true;
            }
            if (a->getType() != b->getType()) {
                return false;
            }
            auto *ia = llvm::dyn_cast< llvm::Instruction >(a);
            auto *ib = llvm::dyn_cast< llvm::Instruction >(b);
            if (ia == nullptr || ib == nullptr || llvm::isa< llvm::PHINode >(ia)
                || llvm::isa< llvm::PHINode >(ib) || ia->mayReadOrWriteMemory()
                || ib->mayReadOrWriteMemory() || !ia->isSameOperationAs(ib))
            {
                return false;
            }
            if (budget == 0) {
                return false;
            }
            --budget;
            if (!proven.insert({ a, b }).second) {
                return true;
            }
            if (ia->getNumOperands() == 2 && ia->isCommutative()) {
                auto try_order = [&](unsigned i0, unsigned i1) {
                    auto saved_proven = proven;
                    auto saved_identity = identity;
                    unsigned saved_budget = budget;
                    if (SameComputation(ia->getOperand(0), ib->getOperand(i0), proven, budget, identity, arm, arms)
                        && SameComputation(ia->getOperand(1), ib->getOperand(i1), proven, budget, identity, arm, arms))
                    {
                        return true;
                    }
                    proven = std::move(saved_proven);
                    identity = std::move(saved_identity);
                    budget = saved_budget;
                    return false;
                };
                return try_order(0, 1) || try_order(1, 0);
            }
            for (unsigned i = 0; i < ia->getNumOperands(); ++i) {
                if (!SameComputation(
                        ia->getOperand(i), ib->getOperand(i), proven, budget, identity, arm, arms
                    ))
                {
                    return false;
                }
            }
            return true;
        }

        // Whether every value the tree reads as a leaf is available at the
        // root, which is where the rewrite reads it.
        //
        // A tree read through a transparent phi follows one arm, and that arm
        // is computed in a predecessor: a leaf inside it - a variable shift, a
        // load, anything the walk stops at - is defined on that path only,
        // however surely the other arms compute the same thing from their own
        // copies of it. A value dominates the phi, and so the root, when every
        // arm's computation reaches it as the very same value, at it or at a
        // value above it in the followed arm (each arm's value is available at
        // the end of its own predecessor, and so is everything it is computed
        // from). So the walk from the root marks what it reaches as available,
        // and at a transparent phi carries on only into the part of the
        // followed arm every arm shares.
        bool LeavesAvailableAtRoot(
            llvm::Instruction *root,
            const llvm::DenseMap< llvm::Value *, llvm::Value * > &phi_redirects,
            const llvm::DenseMap< const llvm::PHINode *, ArmIdentity > &identities,
            llvm::ArrayRef< llvm::Instruction * > tree_insts, const std::vector< llvm::Value * > &leaves
        ) {
            const llvm::DenseSet< const llvm::Value * > tree(tree_insts.begin(), tree_insts.end());
            const llvm::DenseSet< const llvm::Value * > leaf_set(leaves.begin(), leaves.end());
            llvm::DenseSet< llvm::Value * > available;
            llvm::SmallVector< llvm::Value *, 32 > work{ root };
            while (!work.empty()) {
                llvm::Value *value = work.pop_back_val();
                if (!available.insert(value).second || leaf_set.contains(value)) {
                    continue;
                }
                auto *inst = llvm::dyn_cast< llvm::Instruction >(value);
                if (inst == nullptr) {
                    continue;
                }
                if (auto redirect = phi_redirects.find(value); redirect != phi_redirects.end()) {
                    // A reading a sum group asked for stands for a constant.
                    const auto *phi = llvm::dyn_cast< llvm::PHINode >(value);
                    if (phi == nullptr) {
                        continue;
                    }
                    const auto found = identities.find(phi);
                    if (found == identities.end()) {
                        continue;
                    }
                    const ArmIdentity &identity = found->second;
                    const unsigned arms         = phi->getNumIncomingValues();
                    // The arms reaching each value of the followed arm as itself,
                    // at it or above it.
                    llvm::DenseMap< llvm::Value *, llvm::SmallBitVector > covered;
                    llvm::SmallVector< std::pair< llvm::Value *, llvm::SmallBitVector >, 32 > down;
                    down.push_back({ redirect->second, llvm::SmallBitVector(arms) });
                    while (!down.empty()) {
                        auto [node, from_above] = down.pop_back_val();
                        if (auto it = identity.find(node); it != identity.end()) {
                            from_above |= it->second;
                        }
                        auto [entry, inserted] = covered.try_emplace(node, arms);
                        const llvm::SmallBitVector before = entry->second;
                        entry->second |= from_above;
                        if (!inserted && entry->second == before) {
                            continue;
                        }
                        if (entry->second.all()) {
                            work.push_back(node);
                            continue;
                        }
                        auto *below = llvm::dyn_cast< llvm::Instruction >(node);
                        if (below == nullptr || !tree.contains(below) || llvm::isa< llvm::PHINode >(below)) {
                            continue;
                        }
                        for (llvm::Value *operand : below->operands()) {
                            down.push_back({ operand, entry->second });
                        }
                    }
                    continue;
                }
                if (!tree.contains(inst)) {
                    continue;
                }
                for (llvm::Value *operand : inst->operands()) {
                    work.push_back(operand);
                }
            }
            return llvm::all_of(leaves, [&](llvm::Value *leaf) {
                return !llvm::isa< llvm::Instruction >(leaf) || available.contains(leaf);
            });
        }

        // Whether every arm of every transparent phi is the same computation
        // as the arm the collection followed, recording for each phi which
        // values every arm reaches as themselves (`LeavesAvailableAtRoot`).
        bool PhiArmsAreTheSameComputation(
            const llvm::DenseMap< llvm::Value *, llvm::Value * > &phi_redirects,
            llvm::DenseMap< const llvm::PHINode *, ArmIdentity > &identities
        ) {
            llvm::DenseSet< std::pair< llvm::Value *, llvm::Value * > > proven;
            unsigned budget = 4096;
            for (const auto &[phi_val, chosen] : phi_redirects) {
                // The map also carries the readings a sum group asked for
                // (`CollectTree`'s `reads_as`), which are not phis and have no
                // arms to agree.
                auto *phi = llvm::dyn_cast< llvm::PHINode >(phi_val);
                if (phi == nullptr) {
                    continue;
                }
                auto &identity      = identities[phi];
                const unsigned arms = phi->getNumIncomingValues();
                for (unsigned arm = 0; arm < arms; ++arm) {
                    // Per arm: a pair already proved for another arm says
                    // nothing about which values this one shares.
                    proven.clear();
                    if (!SameComputation(
                            phi->getIncomingValue(arm), chosen, proven, budget, identity, arm, arms
                        ))
                    {
                        return false;
                    }
                }
            }
            return true;
        }

        // Whether the collection may read each transparent phi as the arm it
        // followed. The tree is that arm, so every other arm has to be equal
        // to it on every input, or the expression is not the value.
        //
        // This used to be decided by evaluating the arms on eight random
        // inputs. That is no proof: arms that differ only where a comparison
        // or a `select` flips agree on almost every random input, and the
        // other arms' operations were evaluated without the width checks the
        // followed arm passed (a `sext` read as a `zext`). Either way the
        // rewrite was proved against an expression only one path computes.
        // Now every other arm has to be the same computation, which is exact.
        //
        // The arms agreeing is not all: the tree reads its leaves at the root,
        // so each has to be available there (`LeavesAvailableAtRoot`), and a
        // phi whose followed arm reads one that is not is a leaf too.
        bool VerifyPhiArms(
            llvm::Instruction *root,
            const llvm::DenseMap< llvm::Value *, llvm::Value * > &phi_redirects,
            llvm::ArrayRef< llvm::Instruction * > tree_insts,
            const std::vector< llvm::Value * > &leaves
        ) {
            if (phi_redirects.empty()) {
                return true;
            }
            llvm::DenseMap< const llvm::PHINode *, ArmIdentity > identities;
            const bool exact = PhiArmsAreTheSameComputation(phi_redirects, identities);
            if (exact && !LeavesAvailableAtRoot(root, phi_redirects, identities, tree_insts, leaves)) {
                phi_arms_leaf_unavailable.fetch_add(1, std::memory_order_relaxed);
                return false;
            }
            phi_arms_checked.fetch_add(1, std::memory_order_relaxed);
            phi_arms_exact_accept.fetch_add(exact ? 1 : 0, std::memory_order_relaxed);
            return exact;
        }

    } // namespace

    namespace {

        // One sweep of the candidate builder over `roots`, in the order given.
        // A root whose tree swallows a later root wins: the inner one is only
        // reconsidered if the outer candidate goes on to fail, which the caller
        // arranges by feeding `MBACandidate::inner_roots` back in.
        //
        // `shared_cut`, when given, is one rung of `SharedCutMbaCandidate`: the
        // values to keep as leaves and the `node_limit` that names the rung.
        struct SharedCut
        {
            llvm::DenseSet< const llvm::Value * > opaque;
            uint32_t node_limit = kSharedCutLimit;
        };

        // What a slice candidate is collected for: the width to read the root
        // at, and how the root is recovered from those bits (see
        // `SliceMbaCandidate`).
        struct Slice
        {
            uint32_t width            = 0;
            SliceExtension extension = SliceExtension::kNone;
        };

        // What a sum group is collected for: the root's other summands, each
        // with the sign it stands at in the root's sum, and which group of the
        // split this is (see `SumGroupSliceMbaCandidates`). The collection
        // reads every one of them as zero, so the candidate is the group's own
        // sum; the rewrite adds them back.
        struct SumGroup
        {
            std::vector< std::pair< llvm::Value *, bool > > residual;
            uint32_t index = 0;
        };

        // Whether `inst` stands for the sum of its two operands, so that a
        // chain above it may be split there. `or` does only when it is
        // disjoint - the flag that says its operands share no bit, which is
        // what makes it an addition; without it a split there would not be the
        // root's value. A constant operand stops the split: a constant has no
        // leaf support to be grouped by, and reading it as zero would read
        // every other occurrence of that same constant as zero with it.
        bool IsSplittableSum(const llvm::Instruction *inst) {
            if (const auto *gep = ByteGepOf(inst)) {
                return ByteGepIntBase(gep) != nullptr;
            }
            if (inst->getNumOperands() != 2
                || llvm::isa< llvm::Constant >(inst->getOperand(0))
                || llvm::isa< llvm::Constant >(inst->getOperand(1)))
            {
                return false;
            }
            switch (inst->getOpcode()) {
                case llvm::Instruction::Add:
                case llvm::Instruction::Sub: return true;
                case llvm::Instruction::Or:
                    return llvm::cast< llvm::PossiblyDisjointInst >(inst)->isDisjoint();
                default: return false;
            }
        }

        // The candidate's leaves that `v`'s cone reaches - or nothing, when the
        // cone holds a value the candidate's own lists do not name.
        //
        // A phi the collection read through is in neither list: it is not an
        // instruction of the tree and it is not a leaf, only a reading recorded
        // beside them. The leaves beneath such a value are unknown, and a
        // grouping that put a term holding one apart from another could leave a
        // summand read as zero inside the group that is kept - which would drop
        // that summand from the root's value altogether. So an unknown cone
        // refuses the split rather than guessing at it.
        std::optional< llvm::SmallBitVector > LeafSupportOf(
            llvm::Value *v, const llvm::DenseMap< const llvm::Value *, unsigned > &leaf_index,
            const llvm::DenseSet< const llvm::Value * > &tree,
            llvm::DenseMap< llvm::Value *, llvm::SmallBitVector > &memo
        ) {
            if (auto it = memo.find(v); it != memo.end()) {
                return it->second;
            }
            llvm::SmallBitVector support(leaf_index.size());
            llvm::SmallVector< llvm::Value *, 32 > work{ v };
            llvm::DenseSet< llvm::Value * > seen;
            while (!work.empty()) {
                llvm::Value *node = work.pop_back_val();
                if (!seen.insert(node).second) {
                    continue;
                }
                if (auto it = leaf_index.find(node); it != leaf_index.end()) {
                    support.set(it->second);
                    continue;
                }
                if (llvm::isa< llvm::Constant >(node)) {
                    continue;
                }
                auto *inst = llvm::dyn_cast< llvm::Instruction >(node);
                if (inst == nullptr || !tree.contains(inst)) {
                    return std::nullopt;
                }
                for (auto &op : inst->operands()) {
                    work.push_back(op.get());
                }
            }
            memo.try_emplace(v, support);
            return support;
        }

        // The root's sum, split into groups no two of which share a leaf.
        struct SumSplit
        {
            // One entry per summand: the value, and whether it stands negated
            // in the root's sum.
            std::vector< std::pair< llvm::Value *, bool > > terms;
            // One entry per summand: which group it belongs to.
            std::vector< uint32_t > group;
            uint32_t groups = 0;
        };

        // How many summands a chain is taken apart into before the split is
        // given up on. The chain is read only as far as it takes to separate
        // the groups, so this is a guard and not a budget that shapes the
        // answer.
        constexpr size_t kMaxSumTerms = 16;

        // Read `cand`'s root as a sum and group its summands by the leaves they
        // reach.
        //
        // The chain is opened one node at a time and only while the groups have
        // not come apart: the shallowest reading that separates them is the one
        // kept, so a base the function already computes as one value stays one
        // summand and the rewrite reads it back instead of building it again.
        // The node opened is the one reaching the most leaves, which is the one
        // most likely to be holding two groups together.
        std::optional< SumSplit > SplitRootSum(const MBACandidate &cand) {
            if (cand.root == nullptr || !IsSplittableSum(cand.root)) {
                return std::nullopt;
            }
            llvm::DenseMap< const llvm::Value *, unsigned > leaf_index;
            for (size_t i = 0; i < cand.leaf_values.size(); ++i) {
                leaf_index.try_emplace(cand.leaf_values[i], static_cast< unsigned >(i));
            }
            const llvm::DenseSet< const llvm::Value * > tree(cand.tree.begin(), cand.tree.end());
            llvm::DenseMap< llvm::Value *, llvm::SmallBitVector > memo;

            std::vector< std::pair< llvm::Value *, bool > > terms;
            if (const auto *root_gep = ByteGepOf(cand.root)) {
                const auto *itp = ByteGepIntBase(root_gep);
                if (itp == nullptr) {
                    return std::nullopt;
                }
                const llvm::Value *step = root_gep;
                while (const auto *g = ByteGepOf(step)) {
                    llvm::Value *idx = g->getOperand(1);
                    if (!llvm::isa< llvm::Constant >(idx)) {
                        terms.emplace_back(idx, false);
                    }
                    step = g->getPointerOperand();
                }
                llvm::Value *base_int = itp->getOperand(0);
                if (!llvm::isa< llvm::Constant >(base_int)) {
                    terms.emplace_back(base_int, false);
                }
                if (terms.size() < 2) {
                    return std::nullopt;
                }
            } else {
                terms.emplace_back(cand.root, false);
            }
            for (;;) {
                std::vector< llvm::SmallBitVector > support;
                support.reserve(terms.size());
                for (const auto &[term, negated] : terms) {
                    auto reached = LeafSupportOf(term, leaf_index, tree, memo);
                    // A term reaching no leaf at all is a value computed from
                    // constants: reading it as zero is not the same as leaving
                    // it out, so there is nothing to group it by either.
                    if (!reached || reached->none()) {
                        return std::nullopt;
                    }
                    support.push_back(std::move(*reached));
                }

                // Terms that share a leaf are one group, transitively.
                std::vector< uint32_t > parent(terms.size());
                std::iota(parent.begin(), parent.end(), 0U);
                const auto find = [&](uint32_t x) {
                    while (parent[x] != x) {
                        parent[x] = parent[parent[x]];
                        x         = parent[x];
                    }
                    return x;
                };
                for (size_t i = 0; i < terms.size(); ++i) {
                    for (size_t j = i + 1; j < terms.size(); ++j) {
                        if (support[i].anyCommon(support[j])) {
                            parent[find(static_cast< uint32_t >(i))] =
                                find(static_cast< uint32_t >(j));
                        }
                    }
                }
                llvm::DenseMap< uint32_t, uint32_t > label;
                SumSplit split;
                split.group.resize(terms.size());
                for (size_t i = 0; i < terms.size(); ++i) {
                    const auto root = find(static_cast< uint32_t >(i));
                    const auto [it, fresh] = label.try_emplace(root, split.groups);
                    if (fresh) {
                        ++split.groups;
                    }
                    split.group[i] = it->second;
                }
                if (split.groups >= 2) {
                    split.terms = std::move(terms);
                    return split;
                }

                // One group still: open the summand reaching the most leaves.
                size_t widest     = terms.size();
                unsigned reaching = 0;
                for (size_t i = 0; i < terms.size(); ++i) {
                    auto *inst = llvm::dyn_cast< llvm::Instruction >(terms[i].first);
                    if (inst == nullptr || !tree.contains(inst) || !IsSplittableSum(inst)) {
                        continue;
                    }
                    const auto count = static_cast< unsigned >(support[i].count());
                    if (widest == terms.size() || count > reaching) {
                        widest   = i;
                        reaching = count;
                    }
                }
                if (widest == terms.size() || terms.size() + 1 > kMaxSumTerms) {
                    return std::nullopt;
                }
                auto *node          = llvm::cast< llvm::Instruction >(terms[widest].first);
                const bool negated  = terms[widest].second;
                const bool subtract = node->getOpcode() == llvm::Instruction::Sub;
                terms[widest]       = { node->getOperand(0), negated };
                terms.push_back({ node->getOperand(1), negated != subtract });
            }
        }

        void BuildCandidates(
            llvm::ArrayRef< llvm::Instruction * > roots, uint32_t min_ast_size,
            uint32_t max_vars, MbaCostModel cost_model, uint64_t options_tag,
            std::vector< MBACandidate > &candidates, uint32_t max_nodes = 0,
            bool cut_arith_under_bitwise = false, uint32_t max_tree_nodes = 0,
            const DemandedMaskFn &demanded = {}, const SharedCut *shared_cut = nullptr,
            const Slice *slice = nullptr, const SumGroup *sum_group = nullptr,
            bool boolean_cut = false, NarrowReading narrow = NarrowReading::kNone,
            uint32_t wide_cut_nodes = 0
        ) {
            const auto *opaque = shared_cut != nullptr ? &shared_cut->opaque : nullptr;
            // The summands this group leaves out, read as zero wherever the
            // collection meets them. Zero is the identity of every operation
            // the sum chain is built from, and a summand stands in that chain
            // once, so what the root reads as is the group's own sum.
            llvm::DenseMap< llvm::Value *, llvm::Value * > zeroed;
            if (sum_group != nullptr) {
                for (const auto &[term, negated] : sum_group->residual) {
                    zeroed[term] = llvm::Constant::getNullValue(term->getType());
                }
            }
            const auto *reads_as = sum_group != nullptr ? &zeroed : nullptr;
            llvm::DenseSet< llvm::Instruction * > already_in_tree;
            // The roots turned down for their leaves, read again cut short once
            // every root has been collected whole (`wide_cut_nodes`), with the
            // width each was read at.
            llvm::SmallVector< std::pair< llvm::Instruction *, uint32_t >, 16 > wide;

            for (auto *root : roots) {
                auto &inst = *root;
                if (already_in_tree.contains(&inst) != 0u) {
                    DeclinedRoot(inst, "claimed by an enclosing root's tree", 0, 0);
                    continue;
                }

                const auto *gep   = ByteGepOf(&inst);
                const bool ptradd = gep != nullptr;
                // A condition the caller rooted at (`ConditionRootOf`): it is
                // one bit wide, and read at the width of what it compares.
                const auto *condition = llvm::dyn_cast< llvm::ICmpInst >(&inst);
                if (!ptradd && !inst.getType()->isIntegerTy()) {
                    DeclinedRoot(inst, "not an integer", 0, 0);
                    continue;
                }
                // A slice reads the root at the width the caller proved it to
                // be an extension of, not at the width of its type.
                // And a root narrower than what it reads, at the width of that
                // (`NarrowRootsReadWide`), with only its own bits demanded.
                const uint32_t own = ptradd ? 0 : inst.getType()->getIntegerBitWidth();
                const bool widened = narrow_roots_read_wide && slice == nullptr && !ptradd
                    && condition == nullptr && own > 1 && own < 64;
                uint32_t bw = slice != nullptr ? slice->width
                    : ptradd    ? gep->getOperand(1)->getType()->getIntegerBitWidth()
                    : condition ? condition->getOperand(0)->getType()->getIntegerBitWidth()
                    : widened   ? WidthReadUnder(&inst, own)
                                : own;
                if (bw > 64 || bw == 0) {
                    continue;
                }
                const auto compute_demanded_mask = [&](uint32_t width) -> uint64_t {
                    const uint64_t own_bits = width > own && widened ? Bitmask(own) : Bitmask(width);
                    return condition != nullptr ? uint64_t{ 1 }
                        : (!ptradd && demanded)
                        ? CandidateDemand(
                              demanded(&inst), width,
                              slice != nullptr ? slice->extension : SliceExtension::kNone,
                              sum_group != nullptr
                          ) & own_bits
                        : own_bits;
                };
                uint64_t demanded_mask = compute_demanded_mask(bw);
                // The tree the root reads at its own width, what a rewrite of the
                // wide reading is measured against.
                uint32_t own_width_tree_size = 0;
                std::vector< llvm::Instruction * > own_width_tree;
                if (widened && bw > own) {
                    llvm::SmallVector< llvm::Instruction *, 16 > own_insts;
                    std::vector< llvm::Value * > own_leaves;
                    llvm::DenseMap< llvm::Value *, llvm::Value * > own_redirects;
                    CollectTree(&inst, own, own_insts, own_leaves, own_redirects, /*try_phi_transparency=*/false,
                                max_nodes, cut_arith_under_bitwise, max_tree_nodes, opaque, reads_as, narrow,
                                demanded_mask & Bitmask(own));
                    own_width_tree_size = static_cast< uint32_t >(std::max< size_t >(own_insts.size(), 1));
                    own_width_tree.assign(own_insts.begin(), own_insts.end());
                }

                llvm::SmallVector< llvm::Instruction *, 16 > tree_insts;
                std::vector< llvm::Value * > leaves;
                llvm::DenseMap< llvm::Value *, llvm::Value * > phi_redirects;

                // The sweep below is 2^leaves, so every leaf doubles the price
                // of finding out whether the solver can use the tree at all.
                // Auxiliary variables are eliminated only after it has been
                // paid, and the orchestrator then rejects anything still over
                // `max_vars` — so collecting past that budget buys a candidate
                // that has to shed the excess as decoration to survive, at
                // twice the cost per variable of hope. The absolute ceiling
                // stays as a guard against a caller asking for 2^40 entries.
                constexpr uint32_t kPreElimCap = 20;
                const auto over_cap = [&] { return leaves.size() > std::min(max_vars, kPreElimCap); };

                // Verify transparent phis first: if any arm is not the same
                // computation as the one followed, the tree is collected again
                // with the phi as a leaf, and everything below - the size gate,
                // the polynomial check, the fingerprint, the expression - is
                // about that tree. (They used to be taken from the first
                // collection, so a tree whose phi turned out not to be
                // transparent was fingerprinted, and its expression built,
                // against a set of instructions it no longer held; and the size
                // gate ran first, so a phi read through to a constant arm made a
                // tree look two nodes small and declined it before the leaf it
                // really is was ever seen.)
                // Only the transparent phis have arms to agree; a reading a
                // sum group asked for is in the same map (`CollectTree`) and
                // is not one.
                const auto has_phi_redirect = [&] {
                    return llvm::any_of(phi_redirects, [](const auto &entry) {
                        return llvm::isa< llvm::PHINode >(entry.first);
                    });
                };
                //
                // A tree past the leaf cap is collected again the same way when
                // it read through a phi: the arms' cones bring their own leaves,
                // and with the phi a leaf the tree may well fit.
                const llvm::DenseSet< const llvm::Value * > *held = opaque;
                const auto collect = [&](NarrowReading collect_narrow) {
                    tree_insts.clear();
                    leaves.clear();
                    phi_redirects.clear();
                    CollectTree(
                        &inst, bw, tree_insts, leaves, phi_redirects,
                        /*try_phi_transparency=*/true, max_nodes, cut_arith_under_bitwise,
                        max_tree_nodes, held, reads_as, collect_narrow, demanded_mask
                    );
                    if (has_phi_redirect()
                        && (over_cap() || !VerifyPhiArms(&inst, phi_redirects, tree_insts, leaves)))
                    {
                        tree_insts.clear();
                        leaves.clear();
                        phi_redirects.clear();
                        CollectTree(
                            &inst, bw, tree_insts, leaves, phi_redirects,
                            /*try_phi_transparency=*/false, max_nodes, cut_arith_under_bitwise,
                            max_tree_nodes, held, reads_as, collect_narrow, demanded_mask
                        );
                    }
                };

                // A product of two values the tree computes is read as a leaf,
                // and the tree collected again around it: the sum, the masks
                // and the selects above it are still a linear expression, over
                // the product as one more variable. Which products a tree
                // holds otherwise depends on where its collection stopped - a
                // larger `max_tree_nodes` reaches one that a smaller cap left
                // below the cut, and the whole root used to be declined for it.
                // A collection that goes further may meet another product, so
                // this repeats, a few times at most; the root itself a product
                // is declined as before.
                constexpr unsigned kProductRounds = 4;
                llvm::DenseSet< const llvm::Value * > held_products;
                bool polynomial_root = false;
                NarrowReading effective_narrow = narrow;
                collect(effective_narrow);
                // If normal collection stopped immediately at an unshared narrow
                // constant-comparison `select` leaf (leaving a tiny tree like
                // `fshl(select(icmp slt i32 %x, 0, ...))`), retry with exact narrow
                // comparison reading so obfuscated sign-extensions are not dropped
                // before reaching `CobraPass`. Never hijack shared selects or pure
                // bitmasks over selects, which belong to `BooleanCut` and
                // `ReadSelectsUnderTheirDemandedBits`.
                if (tree_insts.size() < min_ast_size && effective_narrow == NarrowReading::kNone
                    && !boolean_cut && max_nodes == 0 && !cut_arith_under_bitwise
                    && shared_cut == nullptr && slice == nullptr && sum_group == nullptr
                    && inst.getOpcode() != llvm::Instruction::And
                    && llvm::any_of(leaves, [&](const llvm::Value *leaf) {
                           const llvm::ICmpInst *cmp = nullptr;
                           const llvm::Instruction *holder = nullptr;
                           if (const auto *sel = llvm::dyn_cast< llvm::SelectInst >(leaf)) {
                               cmp    = llvm::dyn_cast< llvm::ICmpInst >(sel->getCondition());
                               holder = sel;
                           } else if (const auto *ic = llvm::dyn_cast< llvm::ICmpInst >(leaf)) {
                               cmp    = ic;
                               holder = ic;
                           }
                           if (cmp == nullptr
                               || !llvm::isa< llvm::ConstantInt >(cmp->getOperand(1)))
                           {
                               return false;
                           }
                           return llvm::all_of(holder->users(), [&](const llvm::User *u) {
                               const auto *ui = llvm::dyn_cast< llvm::Instruction >(u);
                               return ui != nullptr && llvm::is_contained(tree_insts, ui);
                           });
                       }))
                {
                    effective_narrow = NarrowReading::kSigned;
                    collect(effective_narrow);
                    if (over_cap() || tree_insts.size() < min_ast_size) {
                        effective_narrow = narrow;
                        collect(effective_narrow);
                    }
                }
                for (unsigned round = 0;; ++round) {
                    const llvm::DenseSet< llvm::Value * > collected(tree_insts.begin(), tree_insts.end());
                    const auto products = PolynomialMuls(&inst, collected, phi_redirects);
                    if (products.empty()) {
                        break;
                    }
                    if (round == kProductRounds || llvm::is_contained(products, &inst)) {
                        polynomial_root = true;
                        break;
                    }
                    if (held_products.empty() && opaque != nullptr) {
                        held_products.insert(opaque->begin(), opaque->end());
                    }
                    held_products.insert(products.begin(), products.end());
                    held = &held_products;
                    collect(effective_narrow);
                }
                if (polynomial_root) {
                    DeclinedRoot(inst, "a polynomial multiplication", tree_insts.size(), leaves.size());
                    continue;
                }
                // If `WidthReadUnder` promoted a narrow root past its own width,
                // but `max_nodes` / `max_tree_nodes` / `opaque` stopped the tree
                // before reaching any value wider than `own`, drop back to `own`
                // so reconstruction stays at native width (e.g. `ashr i32` instead
                // of `zext + mul i64 0xFFFFFFFF + lshr 31 + trunc i32`).
                if (widened && bw > own) {
                    const auto is_wider = [&](const llvm::Value *v) {
                        const auto *ity = llvm::dyn_cast< llvm::IntegerType >(v->getType());
                        return ity != nullptr && ity->getBitWidth() > own;
                    };
                    bool has_wider = llvm::any_of(leaves, is_wider);
                    if (!has_wider) {
                        for (const llvm::Instruction *ti : tree_insts) {
                            if (is_wider(ti)) {
                                has_wider = true;
                                break;
                            }
                            if (const auto *cmp = llvm::dyn_cast< llvm::ICmpInst >(ti);
                                cmp != nullptr && is_wider(cmp->getOperand(0)))
                            {
                                has_wider = true;
                                break;
                            }
                            if (const auto ov = OverflowOf(ti);
                                ov && is_wider(ov->op->getArgOperand(0)))
                            {
                                has_wider = true;
                                break;
                            }
                        }
                    }
                    if (!has_wider) {
                        bw                  = own;
                        own_width_tree_size = 0;
                        own_width_tree.clear();
                        demanded_mask = compute_demanded_mask(bw);
                        collect(effective_narrow);
                    }
                }
                if (over_cap()) {
                    DeclinedRoot(inst, "more leaves than max_vars", tree_insts.size(), leaves.size());
                    // `COBRA_DETECT_LEAVES=1`: what those leaves are, and how many phis the
                    // collection read through as the computation of their arms.
                    static const bool leaf_kinds = std::getenv("COBRA_DETECT_LEAVES") != nullptr;
                    if (leaf_kinds) {
                        std::map< std::string, unsigned > kinds;
                        for (const auto *leaf : leaves) {
                            const auto *leaf_inst = llvm::dyn_cast< llvm::Instruction >(leaf);
                            std::string kind = leaf_inst != nullptr ? leaf_inst->getOpcodeName()
                                : llvm::isa< llvm::Argument >(leaf)  ? "argument"
                                                                     : "other";
                            if (leaf->getType()->isIntegerTy()) {
                                kind += ":i" + std::to_string(leaf->getType()->getIntegerBitWidth());
                            }
                            kinds[kind]++;
                        }
                        llvm::errs() << "cobra:   leaves";
                        for (const auto &[kind, count] : kinds) {
                            llvm::errs() << ' ' << kind << '=' << count;
                        }
                        llvm::errs() << ", phis read through " << phi_redirects.size() << '\n';
                    }
                    if ((wide_cut_nodes != 0 || shared_cut_of_wide_roots || dominating_cut_of_wide_roots) && max_nodes == 0
                        && !cut_arith_under_bitwise && shared_cut == nullptr && slice == nullptr
                        && sum_group == nullptr && !boolean_cut && narrow == NarrowReading::kNone)
                    {
                        wide.push_back({ &inst, bw });
                    }
                    continue;
                }

                const bool spans_freeze =
                    llvm::any_of(tree_insts, [](const llvm::Instruction *ti) {
                        return IsTransparentFreeze(ti);
                    });

                // What is known of the leaves' bits is read into the tree as a
                // mask on each such leaf, so it counts toward the size of the
                // expression the tree stands for: `(v ^ C) + v` is two
                // instructions and, with `v` known to lie inside `C`, the
                // five-node expression `((v & C) ^ C) + (v & C)`, which is the
                // one worth the solver's time.
                const std::vector< LeafBits > leaf_bits =
                    LeafBitsOf(leaves, bw, inst.getModule()->getDataLayout(), &inst, spans_freeze);
                const size_t informative_leaves = static_cast< size_t >(
                    std::count_if(leaf_bits.begin(), leaf_bits.end(), [](const LeafBits &bits) {
                        return bits.Informative();
                    })
                );
                if (!(leaves.empty() && !phi_redirects.empty())
                    && tree_insts.size() + informative_leaves < min_ast_size)
                {
                    DeclinedRoot(inst, "smaller than min_ast_size", tree_insts.size(), leaves.size());
                    continue;
                }

                const llvm::DenseSet< llvm::Value * > tree_set(
                    tree_insts.begin(), tree_insts.end()
                );

                // Which of the tree's instructions actually disappear if the root
                // is replaced. The root always does; anything else only follows
                // once every one of its readers has gone. A node that is also
                // stored, or feeds a sibling computation, therefore survives and
                // keeps its own operands alive with it.
                //
                // This is both the honest measure of what a rewrite buys and the
                // right rule for claiming: a surviving node is not subsumed by
                // the root, so it stays eligible to be simplified in its own
                // right - whether the root is examined now or skipped below.
                llvm::DenseSet< llvm::Instruction * > dying{ &inst };
                for (bool growing = true; growing;) {
                    growing = false;
                    for (auto *ti : tree_insts) {
                        if (dying.contains(ti)) {
                            continue;
                        }
                        const bool kConsumed =
                            llvm::all_of(ti->users(), [&](const llvm::User *u) {
                                auto *ui = llvm::dyn_cast< llvm::Instruction >(u);
                                return ui != nullptr && dying.contains(ui);
                            });
                        if (kConsumed) {
                            dying.insert(ti);
                            growing = true;
                        }
                    }
                }

                // `min_ast_size` is meant to keep the solver away from
                // expressions too small to be worth its time. Measured on the
                // collected tree it says the wrong thing about a root that reads
                // values the rest of the block also needs: the tree is large,
                // but replacing the root removes one instruction, so no rewrite
                // can repay the search. What has to clear the bar is the number
                // of instructions actually at stake.
                //
                // Unless the caller prices the whole tree, in which case a root
                // with shared operands is exactly what it means to keep, and the
                // bar has already been cleared by the tree itself.
                //
                // Asked before the root claims its tree: a root this declines is
                // not examined, so the roots inside it have to be.
                // Under `kDyingInstructions`, `tree_insts.size() + informative_leaves >= min_ast_size`
                // has already cleared the AST size bar above. Do NOT drop candidates with
                // `dying.size() < min_ast_size` here: shared-DAG MBA collapses (`shared_tree_collapse`),
                // zero-op constant/identity folds, `kPointerOffset`/`kCompared` shared roots, and
                // short structural cuts (`BoundaryCut`/`SharedCut`/`ReaderMbaCandidates`) routinely
                // have `dying.size() == 1` or `2` and must reach `CobraPass`'s commit-time net-cost
                // gate instead of being silently dropped before synthesis.
                if (cost_model == MbaCostModel::kDyingInstructions && dying.empty()) {
                    continue;
                }

                for (auto *ti : dying) {
                    already_in_tree.insert(ti);
                }

                // Everything past this point — the 2^leaves signature sweep, the
                // AST build and the solve in the caller — is decided entirely by
                // the tree just collected. If a previous run already reached this
                // exact tree there is nothing new to learn, so move on; its dying
                // instructions are claimed above, exactly as an examined root's
                // are. (Claiming the whole tree here took the root's shared
                // operands away from the roots that read them as well.)
                //
                // A re-cut is exempt on both counts. Its fingerprint describes a
                // partial view of the root, so matching it against the record —
                // which is written for the full tree — compares two different
                // things, and it is only ever built because the full tree has
                // already been tried and rejected in this very run.
                MbaFingerprint fingerprint = WithDemandedMask(
                    FingerprintTree(&inst, leaves, tree_set, phi_redirects, leaf_bits), demanded_mask, bw
                );
                if (cost_model == MbaCostModel::kDyingInstructions) {
                    // Under dying-instructions pricing, fold `dying.size()` into the
                    // fingerprint so a root priced out now is skipped while its uses are
                    // unchanged, and automatically re-examined if another reader dies.
                    fingerprint.structure ^=
                        (static_cast< uint64_t >(dying.size()) + 1ULL) * 0x9E3779B97F4A7C15ULL;
                }
                // `COBRA_FINGERPRINT=off` examines every tree again, however
                // it was left. The record says "this exact tree was examined
                // under these options", not "and there is nothing to find", so
                // when a verdict turns out to have depended on something other
                // than the tree the record is what makes it permanent.
                static const bool skip_unchanged = [] {
                    const char *choice = std::getenv("COBRA_FINGERPRINT");
                    return choice == nullptr || std::string_view(choice) != "off";
                }();
                if (skip_unchanged && max_nodes == 0 && !cut_arith_under_bitwise && !boolean_cut
                    && shared_cut == nullptr && slice == nullptr && sum_group == nullptr
                    && FingerprintUnchanged(inst, fingerprint, options_tag))
                {
                    ++NumFingerprintSkips;
                    continue;
                }

                const auto num_vars = static_cast< uint32_t >(leaves.size());
                // Truth-table signature is computed lazily (`EnsureSignature`) ONLY when
                // a candidate misses OutcomeCache and reaches the Boolean-cube search,
                // avoiding O(2^num_vars) evaluation during candidate detection and recuts.
                auto plan = std::make_shared< const TreeEvalPlan >(
                    TreeEvalPlan::Build(&inst, leaves, bw, phi_redirects, leaf_bits)
                );

                // Names are how a solved rewrite's variables are matched back
                // to leaves (`TryBuildVarSupport`), so no two may be the same:
                // an unnamed leaf's `v3` could otherwise be a named leaf's `v3`
                // too, and the rewrite read the wrong one.
                std::vector< std::string > var_names;
                llvm::StringSet<> taken;
                for (uint32_t v = 0; v < num_vars; ++v) {
                    if (leaves[v]->hasName()) {
                        taken.insert(leaves[v]->getName());
                    }
                }
                for (uint32_t v = 0; v < num_vars; ++v) {
                    if (leaves[v]->hasName()) {
                        var_names.push_back(leaves[v]->getName().str());
                        continue;
                    }
                    std::string name = "v" + std::to_string(v);
                    while (!taken.insert(name).second) {
                        name += "'";
                    }
                    var_names.push_back(std::move(name));
                }

                const uint64_t mask = Bitmask(bw);
                auto expr = BuildExprFromIR(&inst, leaves, tree_set, mask, phi_redirects, leaf_bits);

                // Build evaluator lambda for full-width verification.  The
                // plan is shared rather than captured by value so that copying
                // the Evaluator stays cheap; the per-call slot buffer is
                // mutable state owned by the closure, matching the Evaluator
                // thread-safety contract.
                //
                // The plan is built from the IR, so it stands on its own even
                // when no Expr could be: trees holding a select or icmp have no
                // Expr equivalent, and the 2^n signature alone samples each
                // variable at 0 and 1 only. Full-width probing is what keeps
                // those candidates honest, so the evaluator is always provided.
                Evaluator evaluator = [plan,
                                       scratch = std::vector< uint64_t >(plan->SlotCount())](
                                          const std::vector< uint64_t > &vals
                                      ) mutable -> uint64_t {
                    return plan->Evaluate(vals.data(), vals.size(), scratch);
                };

                // Everything the tree covers apart from the root itself. If the
                // root turns out to be irreducible these are where a smaller,
                // reducible expression can still be hiding.
                std::vector< llvm::Instruction * > inner_roots;
                for (auto *ti : tree_insts) {
                    if (ti != &inst && IsMbaRoot(ti) && ti->getType()->isIntegerTy()
                        && ti->getType()->getIntegerBitWidth() <= 64)
                    {
                        inner_roots.push_back(ti);
                    }
                }

                // `spans_freeze` was already computed above before `LeafBitsOf`.
                // What the whole expression costs, the yardstick of
                // `MbaCostModel::kTreeInstructions`, without the `freeze`s the
                // rest of the function keeps. The tree is read through such a
                // freeze and a rewrite need not read it, but it cannot take it
                // away: once the clean-up has merged the rewrite's operators
                // with the ones the freeze's other readers keep, the value the
                // rewrite rebuilt below the freeze is read through it again
                // (`InstCombine` gives every use the freeze dominates the
                // frozen value), and the root's tree is the one it replaced.
                // Priced in, a freeze made the same expression read around it
                // one instruction cheaper than itself: the rewrite was taken,
                // undone by the clean-up, and taken again on every run. A
                // freeze that dies with the root is one the rewrite removes.
                const auto kept_freeze = [&](const llvm::Instruction *ti) {
                    return IsTransparentFreeze(ti) && !dying.contains(ti);
                };
                const auto kept_freezes = static_cast< uint32_t >(llvm::count_if(tree_insts, kept_freeze));
                std::vector< llvm::Instruction * > priced_tree;
                llvm::copy_if(tree_insts, std::back_inserter(priced_tree), [&](const llvm::Instruction *ti) {
                    return !kept_freeze(ti);
                });
                const bool poison_reaches_root = !has_phi_redirect() && !spans_freeze
                    && llvm::none_of(tree_insts, [](const llvm::Instruction *ti) {
                           return llvm::isa< llvm::SelectInst >(ti);
                       });

                // Before `leaves` is moved into the candidate.
                auto leaves_copy = leaves;
                candidates.push_back(
                    MBACandidate{ .root        = &inst,
                                  .leaf_values = std::move(leaves),
                                  .leaf_bits   = leaf_bits,
                                  .leaf_widths = LeafWidthsOf(leaves_copy, bw),
                                  .var_names   = std::move(var_names),
                                  .sig         = {},
                                  .bitwidth    = bw,
                                  .expr        = std::move(expr),
                                  .evaluator   = std::move(evaluator),
                                  .fingerprint = fingerprint,
                                  .inner_roots = std::move(inner_roots),
                                  .dying_count = static_cast< uint32_t >(dying.size()),
                                  .tree        = { tree_insts.begin(), tree_insts.end() },
                                  .dying       = { dying.begin(), dying.end() },
                                  .poison_reaches_root = poison_reaches_root,
                                  .node_limit = sum_group != nullptr
                                      ? SumGroupNodeLimit(
                                            sum_group->index, slice != nullptr ? slice->width : 0
                                        )
                                      : slice != nullptr ? SliceNodeLimit(slice->width)
                                      : shared_cut != nullptr ? shared_cut->node_limit
                                      : cut_arith_under_bitwise ? kBoundaryCutLimit
                                      : boolean_cut             ? kBooleanCutLimit
                                                                : max_nodes,
                                  .tree_size    = static_cast< uint32_t >(tree_insts.size()) - kept_freezes,
                                  .priced_tree  = std::move(priced_tree),
                                  .own_width_tree_size = own_width_tree_size,
                                  .own_width_tree      = std::move(own_width_tree),
                                  .boundary_cut  = cut_arith_under_bitwise,
                                  .demanded_mask = demanded_mask,
                                  .spans_freeze  = spans_freeze,
                                  .spans_select  = llvm::any_of(
                                      tree_insts,
                                      [&](const llvm::Instruction *ti) {
                                          return llvm::isa< llvm::SelectInst >(ti)
                                              && !phi_redirects.contains(ti);
                                      }
                                  ),
                                  .holds_comparison = llvm::any_of(
                                      tree_insts,
                                      [&](const llvm::Instruction *ti) {
                                          return (llvm::isa< llvm::ICmpInst >(ti)
                                                  || llvm::isa< llvm::SelectInst >(ti))
                                              && !phi_redirects.contains(ti);
                                      }
                                  ),
                                  .slice_extension = slice != nullptr ? slice->extension
                                                                     : SliceExtension::kNone,
                                  .sum_residual = sum_group != nullptr ? sum_group->residual
                                      : std::vector< std::pair< llvm::Value *, bool > >{} }
                );
            }

            // Each is read first at the cut over the fewest leaves, the smallest
            // such cut: where the values below the root come together again, as
            // `-y` written over `~y` and `y` does at `y`. A cut that only stops
            // short of a value it then reads twice is no smaller a question, and
            // read first it is answered alone - the shift inside such a negation
            // rewritten as a product, which leaves nothing of the identity for
            // the root above it. A cut is collected on its own, so what it claims
            // is its own: the roots inside a wide root are still collected whole
            // above.
            for (const auto &[root, width] : wide) {
                // First the cut at the values the tree reads more than once,
                // the first rung of the shared-value ladder (`SharedCutMbaCandidate`,
                // which takes it on from there): where an identity over one value
                // comes together again, however many levels it is written in. A
                // breadth-first cut stops at a depth, and one more level of the
                // same identity - `~y` written as `-y - 1` - moves the value it
                // is over past that depth.
                {
                    llvm::SmallVector< llvm::Instruction *, 16 > full_insts;
                    std::vector< llvm::Value * > full_leaves;
                    llvm::DenseMap< llvm::Value *, llvm::Value * > full_redirects;
                    const uint64_t wide_dem = demanded
                        ? CandidateDemand(demanded(root), width, SliceExtension::kNone, false)
                        : Bitmask(width);
                    CollectTree(
                        root, width, full_insts, full_leaves, full_redirects, true, 0, false, max_tree_nodes,
                        nullptr, nullptr, NarrowReading::kNone, wide_dem
                    );
                    const bool wide_has_phi = llvm::any_of(full_redirects, [](const auto &entry) {
                        return llvm::isa< llvm::PHINode >(entry.first);
                    });
                    // The value(s) every path to the leaves passes through: the root over them.
                    if (dominating_cut_of_wide_roots && !wide_has_phi) {
                        const auto doms = DominatingValues(root, full_insts, full_leaves);
                        for (uint32_t idx = 0; idx < doms.size(); ++idx) {
                            SharedCut over;
                            over.opaque.insert(doms[idx]);
                            over.node_limit = DominatingCutNodeLimit(idx);
                            BuildCandidates(
                                { root }, min_ast_size, max_vars, cost_model, options_tag, candidates, 0, false,
                                max_tree_nodes, demanded, &over
                            );
                        }
                    }
                    if (!shared_cut_of_wide_roots && wide_cut_nodes == 0) {
                        continue;
                    }
                    const llvm::DenseSet< const llvm::Value * > full_set(full_insts.begin(), full_insts.end());
                    SharedCut cut;
                    for (auto *ti : full_insts) {
                        if (ti != root && ti->getType()->isIntegerTy()
                            && llvm::count_if(ti->uses(), [&](const llvm::Use &use) {
                                return full_set.contains(use.getUser());
                            }) > 1)
                        {
                            cut.opaque.insert(ti);
                        }
                    }
                    if (!cut.opaque.empty()) {
                        BuildCandidates(
                            { root }, min_ast_size, max_vars, cost_model, options_tag, candidates, 0, false,
                            max_tree_nodes, demanded, &cut
                        );
                    }
                }
                // `SharedCutOfWideRoots` alone: that cut and no ladder.
                if (wide_cut_nodes == 0) {
                    continue;
                }
                uint32_t first  = 0;
                size_t fewest   = 0;
                for (uint32_t nodes = 1; nodes <= wide_cut_nodes; ++nodes) {
                    llvm::SmallVector< llvm::Instruction *, 16 > cut_insts;
                    std::vector< llvm::Value * > cut_leaves;
                    llvm::DenseMap< llvm::Value *, llvm::Value * > cut_redirects;
                    CollectTree(root, width, cut_insts, cut_leaves, cut_redirects, true, nodes);
                    if (cut_insts.size() < nodes) {
                        break;
                    }
                    if (cut_insts.size() >= min_ast_size && (first == 0 || cut_leaves.size() < fewest)) {
                        first  = nodes;
                        fewest = cut_leaves.size();
                    }
                }
                for (uint32_t nodes = first; nodes != 0 && nodes <= wide_cut_nodes; ++nodes) {
                    const size_t before = candidates.size();
                    BuildCandidates(
                        { root }, min_ast_size, max_vars, cost_model, options_tag, candidates, nodes,
                        false, 0, demanded
                    );
                    if (candidates.size() > before) {
                        for (size_t idx = before; idx < candidates.size(); ++idx) {
                            candidates[idx].from_wide_root = true;
                        }
                        break;
                    }
                }
            }
        }

    } // namespace

    SharedValuesRead::SharedValuesRead(bool on) : previous_(shared_values_read) { shared_values_read = on; }

    BitIntrinsicsRead::BitIntrinsicsRead(bool on) : previous_(bit_intrinsics_read) { bit_intrinsics_read = on; }

    BitIntrinsicsRead::~BitIntrinsicsRead() { bit_intrinsics_read = previous_; }

    SharedValuesRead::~SharedValuesRead() { shared_values_read = previous_; }

    HeldConstantProducts::HeldConstantProducts(unsigned kind) : previous_(held_product_kind) {
        held_product_kind = kind;
    }

    HeldConstantProducts::~HeldConstantProducts() { held_product_kind = previous_; }

    DominatingCutOfWideRoots::DominatingCutOfWideRoots(bool on) : previous_(dominating_cut_of_wide_roots) {
        dominating_cut_of_wide_roots = on;
    }

    DominatingCutOfWideRoots::~DominatingCutOfWideRoots() { dominating_cut_of_wide_roots = previous_; }

    SharedCutOfWideRoots::SharedCutOfWideRoots(bool on) : previous_(shared_cut_of_wide_roots) {
        shared_cut_of_wide_roots = on;
    }

    SharedCutOfWideRoots::~SharedCutOfWideRoots() { shared_cut_of_wide_roots = previous_; }

    NarrowRootsReadWide::NarrowRootsReadWide(bool on) : previous_(narrow_roots_read_wide) {
        narrow_roots_read_wide = on;
    }

    NarrowRootsReadWide::~NarrowRootsReadWide() { narrow_roots_read_wide = previous_; }

    uint32_t WidthReadUnder(const llvm::Instruction *root, uint32_t own) {
        // Bounded: the cone of a root can be most of a function.
        constexpr size_t kMaxVisited = 256;
        uint32_t widest = own;
        llvm::SmallPtrSet< const llvm::Instruction *, 32 > seen;
        llvm::SmallVector< const llvm::Instruction *, 32 > work{ root };
        const auto wider = [&](const llvm::Value *value) -> uint32_t {
            const auto *type = llvm::dyn_cast< llvm::IntegerType >(value->getType());
            return type != nullptr && type->getBitWidth() > own && type->getBitWidth() <= 64
                ? type->getBitWidth()
                : 0;
        };
        while (!work.empty() && seen.size() < kMaxVisited) {
            const auto *inst = work.pop_back_val();
            if (!seen.insert(inst).second) {
                continue;
            }
            // A comparison of wider values joins a tree of their width only, and
            // so does the overflow of a subtraction of them.
            if (llvm::isa< llvm::ICmpInst >(inst)) {
                if (const uint32_t width = wider(inst->getOperand(0))) {
                    widest = std::max(widest, width);
                    continue;
                }
            }
            if (const auto overflow = OverflowOf(inst)) {
                if (const uint32_t width = wider(overflow->op->getArgOperand(0))) {
                    widest = std::max(widest, width);
                    continue;
                }
            }
            for (const llvm::Value *operand : inst->operands()) {
                const auto *def = llvm::dyn_cast< llvm::Instruction >(operand);
                if (def == nullptr || !IsMbaInstruction(def)) {
                    continue;
                }
                // A wider value is read at `own` bits only where its low bits
                // are a function of its operands' low bits; the rest stop the
                // narrow reading, and are what the wide one is for.
                if (const uint32_t width = wider(def)) {
                    if (!WideNodeFitsTreeWidth(def, own)) {
                        widest = std::max(widest, width);
                        continue;
                    }
                }
                work.push_back(def);
            }
        }
        return widest;
    }

    const std::vector< uint64_t > &EnsureSignature(const MBACandidate &cand) {
        const auto num_vars = static_cast< uint32_t >(cand.var_names.size());
        const size_t sig_len = num_vars <= 20 ? (size_t{ 1 } << num_vars) : 0;
        if (!cand.sig.empty() || sig_len == 0) {
            return cand.sig;
        }
        cand.sig.resize(sig_len);
        std::vector< uint64_t > inputs(num_vars);
        // Copy Evaluator closure locally so concurrent or const calls stay safe.
        Evaluator eval = cand.evaluator;
        for (size_t i = 0; i < sig_len; ++i) {
            for (uint32_t v = 0; v < num_vars; ++v) {
                inputs[v] = (i >> v) & 1;
            }
            cand.sig[i] = eval(inputs);
        }
        return cand.sig;
    }

    std::vector< MBACandidate > DetectMbaCandidates(
        llvm::Function &f, uint32_t min_ast_size, uint32_t max_vars, uint64_t options_tag,
        MbaCostModel cost_model, uint32_t max_tree_nodes, const DemandedMaskFn &demanded,
        bool read_conditions, uint32_t wide_cut_nodes,
        const llvm::SmallPtrSetImpl< const llvm::BasicBlock * > *active_blocks
    ) {
        // Post-order: process uses before defs across blocks. Within each block,
        // reverse iteration hits outermost roots first, so the largest MBA tree
        // claims inner nodes before they can be emitted as standalone candidates.
        std::vector< llvm::Instruction * > roots;
        for (auto *bb : post_order(&f)) {
            if (active_blocks != nullptr && !active_blocks->contains(bb)) {
                continue;
            }
            for (auto &inst : llvm::reverse(*bb)) {
                if (IsMbaRoot(&inst)
                    || (read_conditions && ConditionRootOf(&inst) != nullptr))
                {
                    roots.push_back(&inst);
                }
            }
        }

        std::vector< MBACandidate > candidates;
        {
            static const bool trace = std::getenv("COBRA_DETECT_DEBUG") != nullptr;
            if (trace) {
                // How much of the function is addressed through a chain of byte
                // geps rather than through one sum: a chain is an addition the
                // detector cannot see, because `getelementptr` is not an MBA
                // opcode, so every identity the obfuscator wrote across it is
                // cut in half before a candidate is even built.
                size_t chained = 0;
                for (const auto &block : f) {
                    for (const auto &inst : block) {
                        const auto *gep = llvm::dyn_cast< llvm::GetElementPtrInst >(&inst);
                        if (gep != nullptr
                            && llvm::isa< llvm::GetElementPtrInst >(gep->getPointerOperand()))
                        {
                            ++chained;
                        }
                    }
                }
                llvm::errs() << "cobra: detect over " << f.getName() << ": " << roots.size()
                             << " root(s) of " << f.getInstructionCount() << " instruction(s), "
                             << chained << " chained byte gep(s)\n";
                if (const char *where = std::getenv("COBRA_DETECT_DUMP")) {
                    static unsigned sequence = 0;
                    std::error_code code;
                    llvm::raw_fd_ostream out(
                        std::string(where) + "/detect-" + std::to_string(++sequence) + ".ll", code
                    );
                    if (!code) {
                        out << f;
                    }
                }
            }
        }
        BuildCandidates(
            roots, min_ast_size, max_vars, cost_model, options_tag, candidates, 0, false,
            max_tree_nodes, demanded, nullptr, nullptr, nullptr, false, NarrowReading::kNone, wide_cut_nodes
        );
        return candidates;
    }

    std::vector< MBACandidate > ExpandMbaCandidate(
        llvm::ArrayRef< llvm::Instruction * > inner_roots, uint32_t min_ast_size,
        uint32_t max_vars, uint64_t options_tag, MbaCostModel cost_model,
        uint32_t max_tree_nodes, const DemandedMaskFn &demanded, uint32_t wide_cut_nodes
    ) {
        std::vector< MBACandidate > candidates;
        BuildCandidates(
            inner_roots, min_ast_size, max_vars, cost_model, options_tag, candidates, 0, false,
            max_tree_nodes, demanded, nullptr, nullptr, nullptr, false, NarrowReading::kNone, wide_cut_nodes
        );
        return candidates;
    }

    std::vector< MBACandidate > RecutMbaCandidate(
        const MBACandidate &cand, uint32_t min_ast_size, uint32_t max_vars,
        uint32_t max_recut_nodes, uint32_t max_recut_vars, uint64_t options_tag,
        MbaCostModel cost_model, const DemandedMaskFn &demanded
    ) {
        std::vector< MBACandidate > candidates;
        if (cand.root == nullptr || cand.node_limit >= max_recut_nodes) {
            return candidates;
        }

        // A cut is a search over the ways this root could have been written, and
        // the solver only finds identities over a few variables at a time. A
        // collection that already ends in many independent leaves is not one the
        // expansion buried anything in — its cuts are smaller expressions with
        // no fewer variables, which is the direction the search gets worse in.
        if (cand.node_limit == 0 && cand.var_names.size() > max_recut_vars) {
            return candidates;
        }

        // For ordinary full-root candidates (`!cand.from_wide_root`), replace the
        // 10-rung BFS recut ladder (`nodes = 3..12`) with compact targeted rungs
        // (`{3, 5, 8}`, or `{3, 4, 5, 8}` when the tree holds a comparison).
        // Wide-root cuts (`cand.from_wide_root`) keep incremental stepping so narrow
        // wrappers over wide hash chains are still discovered.
        if (!cand.from_wide_root) {
            if (cand.node_limit == 0 && cand.tree_size <= 4) {
                return candidates;
            }
            static constexpr uint32_t kCmpRungs[] = { 3, 4, 5, 8 };
            static constexpr uint32_t kStdRungs[] = { 3, 5, 8 };
            const auto rungs = cand.holds_comparison ? llvm::ArrayRef< uint32_t >(kCmpRungs)
                                                     : llvm::ArrayRef< uint32_t >(kStdRungs);
            for (const uint32_t nodes : rungs) {
                if (nodes <= cand.node_limit || nodes > max_recut_nodes) {
                    continue;
                }
                if (cand.node_limit == 0 && nodes >= cand.tree_size) {
                    continue;
                }
                BuildCandidates(
                    { cand.root }, min_ast_size, max_vars, cost_model, options_tag, candidates,
                    nodes, false, 0, demanded
                );
                if (candidates.empty()) {
                    continue;
                }
                if (candidates.front().tree_size < nodes) {
                    candidates.clear();
                    return candidates;
                }
                return candidates;
            }
            return candidates;
        }

        // Wide-root incremental stepping: smallest cut first.
        for (uint32_t nodes = cand.node_limit + 1; nodes <= max_recut_nodes; ++nodes) {
            BuildCandidates(
                { cand.root }, min_ast_size, max_vars, cost_model, options_tag, candidates,
                nodes, false, 0, demanded
            );
            if (candidates.empty()) {
                continue;
            }

            // A cut that did not spend its whole budget ran out of tree first,
            // so it is the full collection — which is the candidate that sent
            // us here. There is nothing left to cut.
            if (candidates.front().tree_size < nodes) {
                candidates.clear();
            } else {
                for (auto &c : candidates) {
                    c.from_wide_root = true;
                }
            }
            return candidates;
        }

        return candidates;
    }

    namespace {

        // Whether a full-width candidate contains wide shifts or comparisons
        // that narrow collection at `width` bits cannot read through, making a
        // full-width demanded slice (`demanded_mask = Bitmask(width)`) needed.
        bool NeedsFullWidthDemandedSlice(const MBACandidate &cand, uint32_t width) {
            for (const llvm::Instruction *ti : cand.tree) {
                if (const auto *cmp = llvm::dyn_cast< llvm::ICmpInst >(ti)) {
                    if (cmp->getOperand(0)->getType()->isIntegerTy()
                        && cmp->getOperand(0)->getType()->getIntegerBitWidth() > width)
                    {
                        return true;
                    }
                } else if (ti->getOpcode() == llvm::Instruction::LShr
                           || ti->getOpcode() == llvm::Instruction::AShr)
                {
                    if (ti->getType()->isIntegerTy() && ti->getType()->getIntegerBitWidth() > width) {
                        if (const auto *amt = llvm::dyn_cast< llvm::ConstantInt >(ti->getOperand(1));
                            amt == nullptr || amt->getValue().uge(width - 1))
                        {
                            return true;
                        }
                    }
                }
            }
            return false;
        }

        MBACandidate BuildFullWidthDemandedSlice(
            const MBACandidate &source, uint32_t width, SliceExtension extension,
            uint32_t node_limit
        ) {
            MBACandidate out;
            out.root               = source.root;
            out.leaf_values        = source.leaf_values;
            out.leaf_bits          = source.leaf_bits;
            out.leaf_widths        = source.leaf_widths;
            out.var_names          = source.var_names;
            out.bitwidth           = source.bitwidth;
            out.expr               = source.expr != nullptr ? CloneExpr(*source.expr) : nullptr;
            out.evaluator          = source.evaluator;
            out.inner_roots        = source.inner_roots;
            out.dying_count        = source.dying_count;
            out.tree               = source.tree;
            out.dying              = source.dying;
            out.poison_reaches_root = source.poison_reaches_root;
            out.node_limit         = node_limit;
            out.tree_size          = source.tree_size;
            out.priced_tree        = source.priced_tree;
            out.own_width_tree_size = source.own_width_tree_size;
            out.own_width_tree     = source.own_width_tree;
            out.boundary_cut       = source.boundary_cut;
            out.demanded_mask      = CandidateDemand(
                source.demanded_mask, width, extension, !source.sum_residual.empty()
            );
            out.fingerprint        = WithDemandedMask(source.fingerprint, out.demanded_mask, out.bitwidth);
            out.spans_freeze       = source.spans_freeze;
            out.spans_select       = source.spans_select;
            out.holds_comparison   = source.holds_comparison;
            out.slice_extension    = extension;
            out.slice_width        = width;
            out.sum_residual       = source.sum_residual;
            out.reader_uses        = source.reader_uses;
            return out;
        }

    } // namespace

    llvm::SmallVector< uint32_t, 4 > SliceWidthsOf(const MBACandidate &cand) {
        llvm::SmallVector< uint32_t, 4 > widths;
        const bool wide_cut =
            IsSharedCutLimit(cand.node_limit) || IsDominatingCutLimit(cand.node_limit);
        const bool int_gep =
            ByteGepOf(cand.root) != nullptr && ByteGepIntBase(ByteGepOf(cand.root)) != nullptr;
        if (cand.root == nullptr
            || (cand.node_limit != 0 && !IsWholeSumGroupLimit(cand.node_limit) && !wide_cut)
            || (ByteGepOf(cand.root) != nullptr && !int_gep)
            || (!int_gep && !cand.root->getType()->isIntegerTy()))
        {
            return widths;
        }
        const uint32_t bw = int_gep ? cand.bitwidth : cand.root->getType()->getIntegerBitWidth();
        if (bw > 64) {
            return widths;
        }
        const auto add_width = [&](uint32_t w) {
            if (w >= 2 && w < bw && !llvm::is_contained(widths, w)) {
                widths.push_back(w);
            }
        };
        for (const auto *node : cand.tree) {
            if (node->getOpcode() == llvm::Instruction::ZExt
                || node->getOpcode() == llvm::Instruction::SExt)
            {
                const auto *source = node->getOperand(0)->getType();
                if (source->isIntegerTy()) {
                    add_width(source->getIntegerBitWidth());
                }
            } else if (bw == 64) {
                if (node->getOpcode() == llvm::Instruction::Shl
                    || node->getOpcode() == llvm::Instruction::LShr
                    || node->getOpcode() == llvm::Instruction::AShr)
                {
                    if (const auto *amt = llvm::dyn_cast< llvm::ConstantInt >(node->getOperand(1));
                        amt != nullptr && (amt->getValue() == 32 || amt->getValue() == 31))
                    {
                        add_width(32);
                    }
                } else if (node->getOpcode() == llvm::Instruction::And
                           || node->getOpcode() == llvm::Instruction::Select)
                {
                    for (const llvm::Value *op : node->operands()) {
                        if (const auto *ci = llvm::dyn_cast< llvm::ConstantInt >(op);
                            ci != nullptr && ci->getBitWidth() == 64)
                        {
                            const uint64_t v = ci->getZExtValue();
                            if (v == 0xFFFFFFFFULL || v == 0xFFFFFFFF00000000ULL) {
                                add_width(32);
                            }
                        }
                    }
                }
            }
        }
        for (const uint32_t lw : cand.leaf_widths) {
            add_width(lw);
        }
        if (bw == 64) {
            for (const auto &bits : cand.leaf_bits) {
                if ((bits.zero & 0xFFFFFFFF00000000ULL) == 0xFFFFFFFF00000000ULL) {
                    add_width(32);
                }
            }
        }
        // Narrowest first: the narrowest slice is the strongest claim about the
        // root and the smallest problem to hand the solver, and a root that is
        // the extension of its low 8 bits is also the extension of its low 32,
        // so the answer found at 8 covers the one at 32.
        llvm::sort(widths);
        return widths;
    }

    uint64_t
    CandidateDemand(uint64_t root_demand, uint32_t width, SliceExtension extension, bool sum_group) {
        uint64_t demand = root_demand;
        if (sum_group && demand != 0) {
            const auto top = static_cast< uint32_t >(std::bit_width(demand));
            demand         = Bitmask(top);
        }
        if (extension == SliceExtension::kSign && width < 64 && (demand & ~Bitmask(width)) != 0) {
            demand |= uint64_t{ 1 } << (width - 1);
        }
        return demand & Bitmask(width);
    }

    std::vector< MBACandidate > SliceMbaCandidate(
        const MBACandidate &cand, uint32_t width, SliceExtension extension,
        uint32_t min_ast_size, uint32_t max_vars, uint64_t options_tag,
        MbaCostModel cost_model, uint32_t max_tree_nodes, const DemandedMaskFn &demanded
    ) {
        std::vector< MBACandidate > candidates;
        const bool wide_cut =
            IsSharedCutLimit(cand.node_limit) || IsDominatingCutLimit(cand.node_limit);
        const bool boolean_cut = IsBooleanCutLimit(cand.node_limit);
        const bool int_gep =
            ByteGepOf(cand.root) != nullptr && ByteGepIntBase(ByteGepOf(cand.root)) != nullptr;
        const uint32_t root_bw =
            cand.root == nullptr ? 0 : (int_gep ? cand.bitwidth : (cand.root->getType()->isIntegerTy() ? cand.root->getType()->getIntegerBitWidth() : 0));
        if (cand.root == nullptr || (cand.node_limit != 0 && !wide_cut && !boolean_cut)
            || (ByteGepOf(cand.root) != nullptr && !int_gep)
            || extension == SliceExtension::kNone
            || width < 2 || width > kMaxSliceWidth || width >= root_bw)
        {
            return candidates;
        }
        if (!int_gep && !boolean_cut) {
            SharedCut as_collected{ .opaque = {}, .node_limit = 0 };
            if (wide_cut) {
                for (auto *leaf : cand.leaf_values) {
                    as_collected.opaque.insert(leaf);
                }
            }
            const Slice cut{ .width = width, .extension = extension };
            BuildCandidates(
                { cand.root }, min_ast_size, max_vars, cost_model, options_tag, candidates, 0,
                /*cut_arith_under_bitwise=*/false, max_tree_nodes, demanded,
                wide_cut ? &as_collected : nullptr, &cut
            );
            // The root has no reading at this width: the collection kept it as a
            // leaf, so the candidate is the root read back as itself.
            if (!candidates.empty()
                && !llvm::is_contained(candidates.front().tree, candidates.front().root))
            {
                candidates.clear();
            }
        }
        if (cand.expr != nullptr
            && (candidates.empty() || NeedsFullWidthDemandedSlice(cand, width)))
        {
            candidates.push_back(
                BuildFullWidthDemandedSlice(cand, width, extension, DemandedSliceNodeLimit(width))
            );
        }
        return candidates;
    }

    std::vector< MBACandidate > SumGroupSliceMbaCandidates(
        const MBACandidate &cand, uint32_t min_ast_size, uint32_t max_vars,
        uint64_t options_tag, const SumGroupExtensionFn &is_extension,
        MbaCostModel cost_model, uint32_t max_tree_nodes, const DemandedMaskFn &demanded
    ) {
        std::vector< MBACandidate > candidates;
        const bool boolean = IsBooleanCutLimit(cand.node_limit);
        const bool wide_cut =
            IsSharedCutLimit(cand.node_limit) || IsDominatingCutLimit(cand.node_limit);
        const bool int_gep =
            ByteGepOf(cand.root) != nullptr && ByteGepIntBase(ByteGepOf(cand.root)) != nullptr;
        if (cand.root == nullptr || (cand.node_limit != 0 && !boolean && !wide_cut)
            || (ByteGepOf(cand.root) != nullptr && !int_gep)
            || (!int_gep && !cand.root->getType()->isIntegerTy())
            || !is_extension)
        {
            return candidates;
        }
        const uint32_t bw = int_gep ? cand.bitwidth : cand.root->getType()->getIntegerBitWidth();
        if (bw > 64) {
            return candidates;
        }
        const auto split = SplitRootSum(cand);
        if (!split || split->groups < 2 || split->groups > kMaxSumGroups) {
            return candidates;
        }

        // The split is a fact about the root's own collection: no summand left
        // out is reached from inside a group kept, because two summands that
        // reach a common leaf are one group. A group's collection must read the
        // root no further than that one did, or it can reach a summand it
        // reads as zero from where it is not a summand - a phi that was a leaf
        // there turns transparent once the summand holding the other phi is
        // left out, or a node the budget cut off is now within it. So the
        // collection's leaves stay leaves.
        SharedCut as_collected{ .opaque = {}, .node_limit = 0 };
        for (auto *leaf : cand.leaf_values) {
            as_collected.opaque.insert(leaf);
        }

        for (uint32_t index = 0; index < split->groups; ++index) {
            SumGroup group;
            group.index = boolean ? kMaxSumGroups + index : index;
            for (size_t term = 0; term < split->terms.size(); ++term) {
                if (split->group[term] != index) {
                    group.residual.push_back(split->terms[term]);
                }
            }

            // The group read at the root's own width: the expression the claim
            // about it is proved over. It is never queued - what the search is
            // handed is the narrow reading below.
            std::vector< MBACandidate > whole;
            BuildCandidates(
                { cand.root }, min_ast_size, max_vars, cost_model, options_tag, whole, 0,
                /*cut_arith_under_bitwise=*/false, max_tree_nodes, demanded, &as_collected,
                /*slice=*/nullptr, &group, /*boolean_cut=*/boolean,
                boolean ? NarrowReading::kUnsigned : NarrowReading::kNone
            );
            // The root has no reading with the rest of the sum left out: the
            // collection kept it as a leaf, so the candidate is the root read
            // back as itself. (The tree is no smaller than the whole sum's,
            // and must not be asked to be: a summand left out is often a leaf
            // of the full reading already, and what the group changes is which
            // leaves the tree stands on, not how many nodes it holds.)
            if (whole.empty() || !llvm::is_contained(whole.front().tree, whole.front().root)) {
                continue;
            }
            // Probes decide which extension the group is read as; the claim is
            // proved later (`ExtensionClaim`), so a group without an expression
            // has nothing to prove it over.
            if (whole.front().expr == nullptr) {
                continue;
            }
            const auto read = is_extension(whole.front());
            // The group asked for at the width it was read at, no extension: the
            // group itself is the candidate, its sum read whole and the rest of
            // the root's sum added back.
            if (read && read->second == SliceExtension::kNone && read->first == whole.front().bitwidth) {
                whole.front().comparison_free_only = cand.comparison_free_only;
                candidates.push_back(std::move(whole.front()));
                continue;
            }
            if (boolean || !read || read->second == SliceExtension::kNone || read->first < 2
                || read->first > kMaxSliceWidth || read->first >= bw)
            {
                continue;
            }

            const auto &claimed = whole.front();
            const auto claim = std::make_shared< const ExtensionClaim >(
                ExtensionClaim{ .expr = std::shared_ptr< const Expr >(CloneExpr(*claimed.expr)),
                                .bitwidth  = claimed.bitwidth,
                                .vars      = static_cast< uint32_t >(claimed.var_names.size()),
                                .tree_size = static_cast< uint32_t >(claimed.tree_size) }
            );
            std::vector< MBACandidate > sliced;
            if (!int_gep) {
                const Slice cut{ .width = read->first, .extension = read->second };
                BuildCandidates(
                    { cand.root }, min_ast_size, max_vars, cost_model, options_tag, sliced, 0,
                    /*cut_arith_under_bitwise=*/false, max_tree_nodes, demanded, &as_collected, &cut,
                    &group
                );
                if (!sliced.empty()
                    && !llvm::is_contained(sliced.front().tree, sliced.front().root))
                {
                    sliced.clear();
                }
            }
            if (!sliced.empty()) {
                sliced.front().extension_claim = claim;
                candidates.push_back(std::move(sliced.front()));
            }
            if (sliced.empty() || NeedsFullWidthDemandedSlice(claimed, read->first)) {
                auto demanded_slice = BuildFullWidthDemandedSlice(
                    claimed, read->first, read->second,
                    DemandedSumGroupNodeLimit(group.index, read->first)
                );
                demanded_slice.extension_claim = claim;
                candidates.push_back(std::move(demanded_slice));
            }
        }
        return candidates;
    }

    std::vector< MBACandidate > ReaderMbaCandidates(
        const MBACandidate &cand,
        const std::vector< std::pair< uint64_t, std::vector< llvm::Use * > > > &readers,
        uint32_t min_ast_size, uint32_t max_vars, uint64_t options_tag, MbaCostModel cost_model,
        uint32_t max_tree_nodes, const DemandedMaskFn &demanded
    ) {
        std::vector< MBACandidate > candidates;
        if (cand.root == nullptr || cand.node_limit != 0 || !cand.reader_uses.empty()
            || ByteGepOf(cand.root) != nullptr)
        {
            return candidates;
        }
        uint32_t index = 0;
        for (const auto &[mask, uses] : readers) {
            if (index >= kMaxReaderMasks) {
                break;
            }
            llvm::Instruction *root = cand.root;
            const DemandedMaskFn under = [&, mask = mask](llvm::Instruction *inst) -> uint64_t {
                if (inst == root) {
                    return mask;
                }
                return demanded ? demanded(inst) : UINT64_MAX;
            };
            std::vector< MBACandidate > read;
            BuildCandidates(
                { root }, min_ast_size, max_vars, cost_model, options_tag, read, 0,
                /*cut_arith_under_bitwise=*/false, max_tree_nodes, under
            );
            if (read.empty() || read.front().root != root) {
                continue;
            }
            read.front().node_limit  = ReaderNodeLimit(index++);
            read.front().reader_uses = uses;
            candidates.push_back(std::move(read.front()));
        }
        return candidates;
    }

    std::vector< MBACandidate > BoundaryCutMbaCandidate(
        const MBACandidate &cand, uint32_t min_ast_size, uint32_t max_vars,
        uint64_t options_tag, MbaCostModel cost_model, uint32_t max_tree_nodes,
        const DemandedMaskFn &demanded
    ) {
        std::vector< MBACandidate > candidates;
        if (cand.root == nullptr || cand.node_limit != 0) {
            return candidates;
        }
        BuildCandidates(
            { cand.root }, min_ast_size, max_vars, cost_model, options_tag, candidates, 0,
            /*cut_arith_under_bitwise=*/true, max_tree_nodes, demanded
        );
        // A cut that took nothing out is the full collection again.
        if (!candidates.empty() && candidates.front().tree_size >= cand.tree_size) {
            candidates.clear();
        }
        return candidates;
    }

    std::vector< MBACandidate > ShiftedLeafCutMbaCandidate(
        const MBACandidate &cand, uint32_t min_ast_size, uint32_t max_vars,
        uint64_t options_tag, MbaCostModel cost_model, uint32_t max_tree_nodes,
        const DemandedMaskFn &demanded
    ) {
        std::vector< MBACandidate > candidates;
        if (cand.root == nullptr || cand.node_limit != 0) {
            return candidates;
        }
        const llvm::DenseSet< const llvm::Instruction * > tree(cand.tree.begin(), cand.tree.end());
        const auto shifts = [](const llvm::Value *v) {
            const auto *inst = llvm::dyn_cast< llvm::Instruction >(v);
            if (inst == nullptr
                || (inst->getOpcode() != llvm::Instruction::LShr
                    && inst->getOpcode() != llvm::Instruction::AShr))
            {
                return false;
            }
            const auto *amount = llvm::dyn_cast< llvm::ConstantInt >(inst->getOperand(1));
            return amount != nullptr && !amount->isZero();
        };
        // The innermost shifts: the ones nothing below them in the tree shifts. A shift above
        // another is the tree's own arithmetic over it - the halvings of a mixing step shift
        // what the step's own shift took part in - and holding it opaque would hide the
        // identity rather than expose it.
        SharedCut cut;
        cut.node_limit = kShiftedLeafCutLimit;
        for (auto *node : cand.tree) {
            if (!shifts(node)) {
                continue;
            }
            bool innermost = true;
            llvm::SmallVector< const llvm::Value *, 32 > below{ node->getOperand(0) };
            llvm::DenseSet< const llvm::Value * > seen;
            while (!below.empty() && innermost) {
                const auto *v = below.pop_back_val();
                if (!seen.insert(v).second) {
                    continue;
                }
                if (shifts(v)) {
                    innermost = false;
                    break;
                }
                const auto *inst = llvm::dyn_cast< llvm::Instruction >(v);
                if (inst == nullptr || !tree.contains(inst)) {
                    continue;
                }
                for (const auto &operand : inst->operands()) {
                    below.push_back(operand.get());
                }
            }
            if (!innermost) {
                continue;
            }
            // The shift and what it shifts: two variables, which is what the shift makes them.
            cut.opaque.insert(node);
            if (const auto *shifted = llvm::dyn_cast< llvm::Instruction >(node->getOperand(0));
                shifted != nullptr && tree.contains(shifted))
            {
                cut.opaque.insert(shifted);
            }
        }
        if (cut.opaque.empty()) {
            return candidates;
        }
        BuildCandidates(
            { cand.root }, min_ast_size, max_vars, cost_model, options_tag, candidates, 0,
            /*cut_arith_under_bitwise=*/false, max_tree_nodes, demanded, &cut
        );
        return candidates;
    }

    std::vector< MBACandidate > BooleanCutMbaCandidate(
        const MBACandidate &cand, uint32_t min_ast_size, uint32_t max_vars,
        uint64_t options_tag, MbaCostModel cost_model, uint32_t max_tree_nodes,
        const DemandedMaskFn &demanded
    ) {
        std::vector< MBACandidate > candidates;
        if (cand.root == nullptr) {
            return candidates;
        }
        SharedCut cut;
        const SharedCut *cut_ptr = nullptr;
        if (cand.node_limit != 0) {
            if (IsDominatingCutLimit(cand.node_limit)) {
                cut.node_limit = CutBooleanNodeLimit(kDominatingCutLimit - cand.node_limit);
            } else if (cand.node_limit == kSharedCutLimit) {
                cut.node_limit = CutBooleanNodeLimit(kMaxDominatingCuts);
            } else {
                return candidates;
            }
            for (llvm::Value *leaf : cand.leaf_values) {
                if (llvm::isa< llvm::ICmpInst >(leaf)) {
                    continue;
                }
                if (const auto *sel = llvm::dyn_cast< llvm::SelectInst >(leaf);
                    sel != nullptr && llvm::isa< llvm::ICmpInst >(sel->getCondition()))
                {
                    continue;
                }
                cut.opaque.insert(leaf);
            }
            cut_ptr = &cut;
        }
        BuildCandidates(
            { cand.root }, min_ast_size, max_vars, cost_model, options_tag, candidates, 0,
            /*cut_arith_under_bitwise=*/false, max_tree_nodes, demanded, cut_ptr, nullptr, nullptr,
            /*boolean_cut=*/true, NarrowReading::kUnsigned
        );
        // Drop the boolean cut when it pulled in zero new narrow comparisons and
        // produced the exact same tree/expression as the candidate that just ran.
        if (!candidates.empty() && cand.expr != nullptr && candidates.front().expr != nullptr
            && candidates.front().tree_size == cand.tree_size
            && candidates.front().var_names.size() == cand.var_names.size()
            && ExprStructurallyEqual(*candidates.front().expr, *cand.expr))
        {
            candidates.clear();
        }
        return candidates;
    }

    std::vector< MBACandidate > ExactNarrowReadingMbaCandidate(
        const MBACandidate &cand, uint32_t min_ast_size, uint32_t max_vars,
        uint64_t options_tag, MbaCostModel cost_model, uint32_t max_tree_nodes,
        const DemandedMaskFn &demanded
    ) {
        std::vector< MBACandidate > candidates;
        if (cand.root == nullptr) {
            return candidates;
        }
        SharedCut cut;
        const SharedCut *cut_ptr = nullptr;
        if (cand.node_limit != 0) {
            if (IsDominatingCutLimit(cand.node_limit)) {
                cut.node_limit = CutBooleanNodeLimit(kDominatingCutLimit - cand.node_limit);
            } else if (cand.node_limit == kSharedCutLimit) {
                cut.node_limit = CutBooleanNodeLimit(kMaxDominatingCuts);
            } else {
                return candidates;
            }
            for (llvm::Value *leaf : cand.leaf_values) {
                if (llvm::isa< llvm::ICmpInst >(leaf)) {
                    continue;
                }
                if (const auto *sel = llvm::dyn_cast< llvm::SelectInst >(leaf);
                    sel != nullptr && llvm::isa< llvm::ICmpInst >(sel->getCondition()))
                {
                    continue;
                }
                cut.opaque.insert(leaf);
            }
            cut_ptr = &cut;
        }
        BuildCandidates(
            { cand.root }, min_ast_size, max_vars, cost_model, options_tag, candidates, 0,
            /*cut_arith_under_bitwise=*/false, max_tree_nodes, demanded, cut_ptr, nullptr, nullptr,
            /*boolean_cut=*/true, NarrowReading::kSigned
        );
        return candidates;
    }

    std::vector< MBACandidate > CutMbaCandidate(
        llvm::Instruction *root, llvm::ArrayRef< const llvm::Value * > opaque, uint32_t min_ast_size,
        uint32_t max_vars, uint64_t options_tag, MbaCostModel cost_model, uint32_t max_tree_nodes
    ) {
        std::vector< MBACandidate > candidates;
        if (root == nullptr) {
            return candidates;
        }
        SharedCut cut;
        cut.opaque.insert(opaque.begin(), opaque.end());
        BuildCandidates(
            { root }, min_ast_size, max_vars, cost_model, options_tag, candidates, 0, false, max_tree_nodes, {},
            &cut
        );
        return candidates;
    }

    std::vector< MBACandidate > SharedCutMbaCandidate(
        const MBACandidate &cand, uint32_t min_ast_size, uint32_t max_vars,
        uint32_t max_shared_cuts, uint64_t options_tag, MbaCostModel cost_model,
        uint32_t max_tree_nodes, const DemandedMaskFn &demanded
    ) {
        std::vector< MBACandidate > candidates;
        if (cand.root == nullptr) {
            return candidates;
        }

        // The ladder starts at a rejected full collection and is only ever
        // advanced by one of its own rungs.
        uint32_t rung = 0;
        if (cand.node_limit != 0) {
            if (!IsSharedCutLimit(cand.node_limit)) {
                return candidates;
            }
            rung = kSharedCutLimit - cand.node_limit + 1;
        }

        // The full collection again: what it reads more than once is a fact
        // about the whole tree, not about the rung that sent us here. The walk
        // is breadth-first, so `tree_insts` lists the shared values nearest the
        // root first, which is the order the rungs expand them in.
        const uint32_t bw = cand.bitwidth;
        llvm::SmallVector< llvm::Instruction *, 16 > tree_insts;
        std::vector< llvm::Value * > leaves;
        llvm::DenseMap< llvm::Value *, llvm::Value * > phi_redirects;
        CollectTree(
            cand.root, bw, tree_insts, leaves, phi_redirects, /*try_phi_transparency=*/true, 0,
            false, max_tree_nodes, nullptr, nullptr, NarrowReading::kNone, cand.demanded_mask
        );
        const llvm::DenseSet< const llvm::Value * > tree_set(
            tree_insts.begin(), tree_insts.end()
        );
        // Order `tree_insts` topologically from `cand.root` down to leaves
        // (breaking ties among independent nodes by shallowest BFS discovery
        // order). When shared node A depends on shared node B inside the tree,
        // A must appear strictly before B so earlier rungs expand A while still
        // holding B opaque, never expanding B underneath an opaque A.
        llvm::DenseMap< const llvm::Instruction *, uint32_t > bfs_rank;
        llvm::DenseMap< const llvm::Instruction *, uint32_t > in_degree;
        llvm::DenseMap< const llvm::Instruction *, llvm::SmallVector< llvm::Instruction *, 4 > > children;
        for (uint32_t idx = 0; idx < tree_insts.size(); ++idx) {
            bfs_rank[tree_insts[idx]]  = idx;
            in_degree[tree_insts[idx]] = 0;
        }
        for (auto *ti : tree_insts) {
            auto &outs = children[ti];
            for (llvm::Value *op : ti->operands()) {
                auto *op_inst = llvm::dyn_cast< llvm::Instruction >(op);
                if (op_inst == nullptr || op_inst == ti || !tree_set.contains(op_inst)) {
                    continue;
                }
                if (!llvm::is_contained(outs, op_inst)) {
                    outs.push_back(op_inst);
                    ++in_degree[op_inst];
                }
            }
        }
        llvm::SmallVector< llvm::Instruction *, 16 > ready;
        for (auto *ti : tree_insts) {
            if (in_degree[ti] == 0) {
                ready.push_back(ti);
            }
        }
        llvm::SmallVector< llvm::Instruction *, 16 > ordered;
        ordered.reserve(tree_insts.size());
        llvm::DenseSet< const llvm::Instruction * > emitted_topo;
        while (!ready.empty()) {
            auto best_it = std::min_element(ready.begin(), ready.end(), [&](const auto *a, const auto *b) {
                return bfs_rank.lookup(a) < bfs_rank.lookup(b);
            });
            llvm::Instruction *cur = *best_it;
            ready.erase(best_it);
            if (!emitted_topo.insert(cur).second) {
                continue;
            }
            ordered.push_back(cur);
            for (auto *child : children.lookup(cur)) {
                auto &deg = in_degree[child];
                if (deg > 0 && --deg == 0) {
                    ready.push_back(child);
                }
            }
        }
        // Fallback for any nodes in a phi-redirect cycle.
        for (auto *ti : tree_insts) {
            if (emitted_topo.insert(ti).second) {
                ordered.push_back(ti);
            }
        }

        llvm::SmallVector< llvm::Instruction *, 8 > shared;
        for (auto *ti : ordered) {
            if (ti == cand.root || !ti->getType()->isIntegerTy()) {
                continue;
            }
            const auto reads = llvm::count_if(ti->uses(), [&](const llvm::Use &use) {
                return tree_set.contains(use.getUser());
            });
            if (reads > 1) {
                shared.push_back(ti);
            }
        }

        const auto rungs =
            std::min< size_t >({ shared.size(), max_shared_cuts, kSharedCutRungs });
        for (; rung < rungs; ++rung) {
            SharedCut cut;
            cut.opaque.insert(shared.begin() + rung, shared.end());
            cut.node_limit = kSharedCutLimit - rung;
            BuildCandidates(
                { cand.root }, min_ast_size, max_vars, cost_model, options_tag, candidates, 0,
                false, max_tree_nodes, demanded, &cut
            );
            if (candidates.empty()) {
                continue;
            }
            // The rungs only ever grow the tree, so one no larger than the
            // rung that was just rejected is that rung again: the value it
            // expanded is read only from under one that is still opaque.
            if (cand.node_limit != 0 && candidates.front().tree_size <= cand.tree_size) {
                candidates.clear();
                continue;
            }
            // And one that kept nothing out is the full collection.
            if (candidates.front().tree_size >= tree_insts.size()) {
                candidates.clear();
            }
            return candidates;
        }
        return candidates;
    }

    std::vector< MBACandidate > DominatingCutMbaCandidate(
        const MBACandidate &cand, uint32_t min_ast_size, uint32_t max_vars,
        uint64_t options_tag, MbaCostModel cost_model, uint32_t max_tree_nodes,
        const DemandedMaskFn &demanded
    ) {
        std::vector< MBACandidate > candidates;
        if (cand.root == nullptr || cand.node_limit != 0) {
            return candidates;
        }
        const uint32_t bw = cand.bitwidth;
        llvm::SmallVector< llvm::Instruction *, 16 > tree_insts;
        std::vector< llvm::Value * > leaves;
        llvm::DenseMap< llvm::Value *, llvm::Value * > phi_redirects;
        CollectTree(
            cand.root, bw, tree_insts, leaves, phi_redirects, /*try_phi_transparency=*/true, 0,
            false, max_tree_nodes, nullptr, nullptr, NarrowReading::kNone, cand.demanded_mask
        );
        if (llvm::any_of(phi_redirects, [](const auto &entry) {
                return llvm::isa< llvm::PHINode >(entry.first);
            }))
        {
            return candidates;
        }
        const auto doms = DominatingValues(cand.root, tree_insts, leaves);
        for (uint32_t idx = 0; idx < doms.size(); ++idx) {
            SharedCut cut;
            cut.opaque.insert(doms[idx]);
            cut.node_limit = DominatingCutNodeLimit(idx);
            const size_t before = candidates.size();
            BuildCandidates(
                { cand.root }, min_ast_size, max_vars, cost_model, options_tag, candidates, 0,
                false, max_tree_nodes, demanded, &cut
            );
            // Drop any cut that kept the entire tree unchanged.
            if (candidates.size() > before && candidates.back().tree_size >= tree_insts.size()) {
                candidates.pop_back();
            }
        }
        return candidates;
    }

    // An extension of a narrower value is read through: the narrow value is the
    // leaf, held zero-extended, and the extension is part of the tree. That is
    // what lets a tree that narrows and widens the same value again cancel. It
    // also hides a linear tree from the search: the signature is taken on
    // inputs that are 0 or 1, where a sign extension is the value itself, so a
    // tree that is `k * (h ^ sext(b))` reads on the corners as `k * (h ^ b)`, and
    // that candidate is rightly refused at full width, where `b >= 128` tells
    // the two apart. Read with the extension as the leaf the same tree is linear
    // in two full-width variables and found at once.
    std::vector< MBACandidate > ExtensionCutMbaCandidate(
        const MBACandidate &cand, uint32_t min_ast_size, uint32_t max_vars,
        uint64_t options_tag, MbaCostModel cost_model, uint32_t max_tree_nodes,
        const DemandedMaskFn &demanded
    ) {
        std::vector< MBACandidate > candidates;
        if (cand.root == nullptr || cand.node_limit != 0) {
            return candidates;
        }
        const uint32_t bw = cand.bitwidth;
        llvm::SmallVector< llvm::Instruction *, 16 > tree_insts;
        std::vector< llvm::Value * > leaves;
        llvm::DenseMap< llvm::Value *, llvm::Value * > phi_redirects;
        CollectTree(
            cand.root, bw, tree_insts, leaves, phi_redirects, /*try_phi_transparency=*/true, 0,
            false, max_tree_nodes, nullptr, nullptr, NarrowReading::kNone, cand.demanded_mask
        );
        // A condition widened to a word is the reading of conditions' business,
        // not this one's: it is one bit, which the corners do see.
        SharedCut cut;
        for (auto *ti : tree_insts) {
            if (ti == cand.root
                || (ti->getOpcode() != llvm::Instruction::SExt
                    && ti->getOpcode() != llvm::Instruction::ZExt))
            {
                continue;
            }
            const auto *source = ti->getOperand(0)->getType();
            if (source->isIntegerTy() && source->getIntegerBitWidth() > 1
                && source->getIntegerBitWidth() < bw)
            {
                cut.opaque.insert(ti);
            }
        }
        if (cut.opaque.empty()) {
            return candidates;
        }
        cut.node_limit = kExtensionCutLimit;
        BuildCandidates(
            { cand.root }, min_ast_size, max_vars, cost_model, options_tag, candidates, 0, false,
            max_tree_nodes, demanded, &cut
        );
        return candidates;
    }

    MbaFingerprint WithDemandedMask(MbaFingerprint fp, uint64_t mask, uint32_t bitwidth) {
        if (mask != Bitmask(bitwidth)) {
            fp.structure = MixFingerprint(fp.structure, mask);
        }
        return fp;
    }

    std::vector< uint32_t >
    LeafWidthsOf(const std::vector< llvm::Value * > &leaves, const uint32_t bw) {
        std::vector< uint32_t > widths(leaves.size());
        for (size_t i = 0; i < leaves.size(); ++i) {
            widths[i] = NarrowWidth(leaves[i], bw);
        }
        return widths;
    }

    std::unique_ptr< Expr > LeafExpr(const MBACandidate &cand, const uint32_t index) {
        if (index >= cand.leaf_widths.size()) {
            return nullptr;
        }
        const uint64_t mask = Bitmask(cand.bitwidth);
        auto leaf           = Expr::Variable(index);
        uint64_t zero_mask  = mask;
        if (const uint32_t width = cand.leaf_widths[index]; width != 0) {
            zero_mask &= Bitmask(width);
        }
        if (index < cand.leaf_bits.size() && cand.leaf_bits[index].zero != 0) {
            zero_mask &= ~cand.leaf_bits[index].zero;
        }
        if (zero_mask != mask) {
            leaf = Expr::BitwiseAnd(std::move(leaf), Expr::Constant(zero_mask));
        }
        if (index < cand.leaf_bits.size() && cand.leaf_bits[index].one != 0) {
            leaf = Expr::BitwiseOr(std::move(leaf), Expr::Constant(cand.leaf_bits[index].one & mask));
        }
        return leaf;
    }

    void RecordMbaFingerprint(
        llvm::Instruction *inst, const MbaFingerprint &fp, uint64_t options_tag
    ) {
        if (inst == nullptr) {
            return;
        }

        auto &ctx      = inst->getContext();
        auto *i64_type = llvm::Type::getInt64Ty(ctx);
        auto *i32_type = llvm::Type::getInt32Ty(ctx);

        const auto u64 = [&](uint64_t v) -> llvm::Metadata * {
            return llvm::ConstantAsMetadata::get(llvm::ConstantInt::get(i64_type, v));
        };
        const auto u32 = [&](uint32_t v) -> llvm::Metadata * {
            return llvm::ConstantAsMetadata::get(llvm::ConstantInt::get(i32_type, v));
        };

        inst->setMetadata(
            kFingerprintMD,
            llvm::MDNode::get(
                ctx, { u64(fp.structure), u32(fp.depth), u32(fp.num_vars), u64(options_tag) }
            )
        );
    }

    PhiArmCounters PhiArmStatistics() {
        return PhiArmCounters{ .checked          = phi_arms_checked.load(),
                               .exact_accept     = phi_arms_exact_accept.load(),
                               .leaf_unavailable = phi_arms_leaf_unavailable.load() };
    }

    std::optional< MbaFingerprint >
    ComputeMbaFingerprint(llvm::Instruction *inst, uint32_t max_tree_nodes) {
        if (inst == nullptr || !IsMbaRoot(inst)
            || !inst->getType()->isIntegerTy() || inst->getType()->getIntegerBitWidth() > 64)
        {
            return std::nullopt;
        }

        llvm::SmallVector< llvm::Instruction *, 16 > tree_insts;
        std::vector< llvm::Value * > leaves;
        llvm::DenseMap< llvm::Value *, llvm::Value * > phi_redirects;
        const uint32_t bw = inst->getType()->getIntegerBitWidth();
        CollectTree(
            inst, bw, tree_insts, leaves, phi_redirects, /*try_phi_transparency=*/true, 0, false,
            max_tree_nodes
        );
        // As the detector collects it: a phi only read through when its arms
        // are the same computation, or the fingerprint would describe a tree
        // the detector never builds and never match.
        if (!phi_redirects.empty() && !VerifyPhiArms(inst, phi_redirects, tree_insts, leaves)) {
            tree_insts.clear();
            leaves.clear();
            phi_redirects.clear();
            CollectTree(
                inst, bw, tree_insts, leaves, phi_redirects, /*try_phi_transparency=*/false, 0,
                false, max_tree_nodes
            );
        }

        const llvm::DenseSet< llvm::Value * > tree_set(tree_insts.begin(), tree_insts.end());
        return FingerprintTree(
            inst, leaves, tree_set, phi_redirects,
            LeafBitsOf(leaves, bw, inst->getModule()->getDataLayout(), inst)
        );
    }

} // namespace cobra
