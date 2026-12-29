#include "IRReconstructor.h"
#include "cobra/core/BitWidth.h"
#include "cobra/core/ExprUtils.h"
#include "MBADetector.h"
#include "cobra/core/Expr.h"
#include "llvm/ADT/ArrayRef.h"
#include "llvm/ADT/STLFunctionalExtras.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/Value.h"
#include "llvm/Support/KnownBits.h"

#include <bit>
#include <cstdint>
#include <optional>
#include <unordered_map>
#include <vector>

namespace cobra {

    namespace {

        // How many readers of the operands a lookup walks before it gives up
        // and builds the operator. A value read all over a large function has
        // a use list to match, and the instruction wanted is one the rewrite
        // can always afford to build.
        constexpr unsigned kMaxReadersScanned = 256;

        bool MayRead(const llvm::Instruction &inst, const IrReuse &reuse) {
            if (&inst == reuse.before || inst.getParent() == nullptr) {
                return false;
            }
            if (reuse.replaced != nullptr && reuse.replaced->contains(&inst)) {
                return false;
            }
            if (inst.hasPoisonGeneratingAnnotations()
                && (reuse.poisons_root == nullptr || !reuse.poisons_root->contains(&inst)))
            {
                return false;
            }
            return reuse.created.contains(&inst)
                || reuse.dominators->dominates(&inst, reuse.before);
        }

        // The instruction, if the function holds one the rewrite may read,
        // that `matches` among the readers of `lhs` and `rhs`. Whatever
        // computes an operator reads each of its operands, so the shorter of
        // the two use lists holds it, and walking them in step finds the end of
        // the shorter one without measuring either. A constant is read from
        // everywhere in the module and its use list is never walked.
        llvm::Instruction *FindReader(
            llvm::Value *lhs, llvm::Value *rhs, IrReuse &reuse,
            llvm::function_ref< bool(const llvm::Instruction &) > matches
        ) {
            llvm::Value *first  = llvm::isa< llvm::Constant >(lhs) ? nullptr : lhs;
            llvm::Value *second = rhs == nullptr || llvm::isa< llvm::Constant >(rhs) ? nullptr : rhs;
            if (first == nullptr) {
                std::swap(first, second);
            }
            if (first == nullptr) {
                return nullptr;
            }
            const auto accept = [&](llvm::User *user) -> llvm::Instruction * {
                auto *inst = llvm::dyn_cast< llvm::Instruction >(user);
                if (inst == nullptr || !matches(*inst) || !MayRead(*inst, reuse)) {
                    return nullptr;
                }
                return inst;
            };
            auto first_it  = first->user_begin();
            auto second_it = second != nullptr ? second->user_begin() : first->user_end();
            for (unsigned scanned = 0; scanned < kMaxReadersScanned; ++scanned) {
                if (first_it == first->user_end()) {
                    return nullptr;
                }
                if (auto *found = accept(*first_it++)) {
                    return found;
                }
                if (second == nullptr) {
                    continue;
                }
                if (second_it == second->user_end()) {
                    return nullptr;
                }
                if (auto *found = accept(*second_it++)) {
                    return found;
                }
            }
            return nullptr;
        }

        llvm::Value *Read(llvm::Instruction *found, IrReuse &reuse) {
            ++reuse.found;
            if (!reuse.created.contains(found) && reuse.seen.insert(found).second) {
                reuse.reused.push_back(found);
            }
            return found;
        }

        struct SubtreeMemo
        {
            std::unordered_multimap< size_t, std::pair< const Expr *, llvm::Value * > > built;
            llvm::SmallPtrSet< llvm::Instruction *, 16 > own_created;
            const Expr *root_expr = nullptr;
        };

        llvm::Value *Built(llvm::Value *value, IrReuse *reuse, SubtreeMemo *memo = nullptr) {
            if (auto *inst = llvm::dyn_cast< llvm::Instruction >(value)) {
                if (reuse != nullptr) {
                    reuse->created.insert(inst);
                }
                if (memo != nullptr) {
                    memo->own_created.insert(inst);
                }
            }
            return value;
        }

        llvm::Value *EmitBinary(
            llvm::Instruction::BinaryOps opcode, llvm::Value *lhs, llvm::Value *rhs,
            llvm::IRBuilder<> &builder, const char *name, IrReuse *reuse, SubtreeMemo *memo
        ) {
            if (reuse != nullptr) {
                const bool commutative = llvm::Instruction::isCommutative(opcode);
                auto *found = FindReader(lhs, rhs, *reuse, [&](const llvm::Instruction &inst) {
                    if (inst.getOpcode() != opcode) {
                        return false;
                    }
                    return (inst.getOperand(0) == lhs && inst.getOperand(1) == rhs)
                        || (commutative && inst.getOperand(0) == rhs && inst.getOperand(1) == lhs);
                });
                if (found != nullptr) {
                    return Read(found, *reuse);
                }
            }
            return Built(builder.CreateBinOp(opcode, lhs, rhs, name), reuse, memo);
        }

        llvm::Value *EmitCast(
            llvm::Instruction::CastOps opcode, llvm::Value *value, llvm::Type *type,
            llvm::IRBuilder<> &builder, const char *name, IrReuse *reuse, SubtreeMemo *memo
        ) {
            if (value->getType() == type) {
                return value;
            }
            if (reuse != nullptr) {
                auto *found = FindReader(value, nullptr, *reuse, [&](const llvm::Instruction &inst) {
                    return inst.getOpcode() == opcode && inst.getType() == type
                        && inst.getOperand(0) == value;
                });
                if (found != nullptr) {
                    return Read(found, *reuse);
                }
            }
            return Built(builder.CreateCast(opcode, value, type, name), reuse, memo);
        }

        // Narrow comparison operands (`zext`/`sext` + in-range constants) before
        // looking up or emitting an `icmp`.
        void NarrowCompareOperands(
            llvm::CmpInst::Predicate predicate, llvm::Value *&a, llvm::Value *&b
        ) {
            auto *za = llvm::dyn_cast< llvm::ZExtInst >(a);
            auto *zb = llvm::dyn_cast< llvm::ZExtInst >(b);
            auto *sa = llvm::dyn_cast< llvm::SExtInst >(a);
            auto *sb = llvm::dyn_cast< llvm::SExtInst >(b);
            const bool eq_or_ult = predicate == llvm::CmpInst::ICMP_EQ
                || predicate == llvm::CmpInst::ICMP_NE
                || predicate == llvm::CmpInst::ICMP_ULT
                || predicate == llvm::CmpInst::ICMP_ULE
                || predicate == llvm::CmpInst::ICMP_UGT
                || predicate == llvm::CmpInst::ICMP_UGE;
            const bool eq_or_slt = predicate == llvm::CmpInst::ICMP_EQ
                || predicate == llvm::CmpInst::ICMP_NE
                || predicate == llvm::CmpInst::ICMP_SLT
                || predicate == llvm::CmpInst::ICMP_SLE
                || predicate == llvm::CmpInst::ICMP_SGT
                || predicate == llvm::CmpInst::ICMP_SGE;
            if (eq_or_ult && za != nullptr && zb != nullptr
                && za->getSrcTy() == zb->getSrcTy() && za->getSrcTy()->isIntegerTy())
            {
                a = za->getOperand(0);
                b = zb->getOperand(0);
                return;
            }
            if (eq_or_slt && sa != nullptr && sb != nullptr
                && sa->getSrcTy() == sb->getSrcTy() && sa->getSrcTy()->isIntegerTy())
            {
                a = sa->getOperand(0);
                b = sb->getOperand(0);
                return;
            }
            auto narrow_with_const = [&](llvm::CastInst *ext, llvm::Value *other, bool is_zext,
                                         llvm::Value *&out_ext, llvm::Value *&out_other) {
                if (ext == nullptr || !ext->getSrcTy()->isIntegerTy()) {
                    return false;
                }
                auto *ci = llvm::dyn_cast< llvm::ConstantInt >(other);
                if (ci == nullptr) {
                    return false;
                }
                const unsigned narrow_bw = ext->getSrcTy()->getIntegerBitWidth();
                const bool fits = is_zext ? ci->getValue().isIntN(narrow_bw)
                                          : ci->getValue().isSignedIntN(narrow_bw);
                if (!fits) {
                    return false;
                }
                out_ext   = ext->getOperand(0);
                out_other = llvm::ConstantInt::get(ext->getSrcTy(), ci->getValue().trunc(narrow_bw));
                return true;
            };
            if (eq_or_ult && narrow_with_const(za, b, true, a, b)) {
                return;
            }
            if (eq_or_ult && narrow_with_const(zb, a, true, b, a)) {
                return;
            }
            if (eq_or_slt && narrow_with_const(sa, b, false, a, b)) {
                return;
            }
            if (eq_or_slt && narrow_with_const(sb, a, false, b, a)) {
                return;
            }
        }

        // Look up a dominating `ICmpInst` that computes `predicate(lhs, rhs)` either
        // directly (`negated == false`) or logically inverted (`negated == true`),
        // including off-by-one integer constant equivalences (`ult x, C` <->
        // `!(ugt x, C-1)` / `ule x, C-1`, etc.).
        std::pair< llvm::Value *, bool > FindExistingCompare(
            llvm::CmpInst::Predicate predicate, llvm::Value *lhs, llvm::Value *rhs,
            IrReuse *reuse, bool allow_negated
        ) {
            if (reuse == nullptr) {
                return { nullptr, false };
            }
            const auto match_pred = [&](llvm::CmpInst::Predicate p, llvm::Value *a, llvm::Value *b)
                -> llvm::Instruction * {
                const auto swapped = llvm::CmpInst::getSwappedPredicate(p);
                return FindReader(a, b, *reuse, [&](const llvm::Instruction &inst) {
                    const auto *cmp = llvm::dyn_cast< llvm::ICmpInst >(&inst);
                    if (cmp == nullptr) {
                        return false;
                    }
                    return (cmp->getPredicate() == p && cmp->getOperand(0) == a && cmp->getOperand(1) == b)
                        || (cmp->getPredicate() == swapped && cmp->getOperand(0) == b
                            && cmp->getOperand(1) == a);
                });
            };
            if (auto *found = match_pred(predicate, lhs, rhs)) {
                return { Read(found, *reuse), false };
            }
            // Off-by-one constant equivalent (non-negated) and negated lookups.
            const auto try_const_equiv = [&](llvm::CmpInst::Predicate p, llvm::Value *x,
                                             const llvm::ConstantInt *ci, bool want_negated)
                -> llvm::Instruction * {
                const llvm::APInt &v = ci->getValue();
                auto *ty             = ci->getType();
                if (!want_negated) {
                    if (p == llvm::CmpInst::ICMP_ULT && !v.isMinValue()) {
                        return match_pred(llvm::CmpInst::ICMP_ULE, x, llvm::ConstantInt::get(ty, v - 1));
                    }
                    if (p == llvm::CmpInst::ICMP_UGT && !v.isMaxValue()) {
                        return match_pred(llvm::CmpInst::ICMP_UGE, x, llvm::ConstantInt::get(ty, v + 1));
                    }
                    if (p == llvm::CmpInst::ICMP_SLT && !v.isMinSignedValue()) {
                        return match_pred(llvm::CmpInst::ICMP_SLE, x, llvm::ConstantInt::get(ty, v - 1));
                    }
                    if (p == llvm::CmpInst::ICMP_SGT && !v.isMaxSignedValue()) {
                        return match_pred(llvm::CmpInst::ICMP_SGE, x, llvm::ConstantInt::get(ty, v + 1));
                    }
                } else {
                    if (p == llvm::CmpInst::ICMP_ULT && !v.isMinValue()) {
                        return match_pred(llvm::CmpInst::ICMP_UGT, x, llvm::ConstantInt::get(ty, v - 1));
                    }
                    if (p == llvm::CmpInst::ICMP_UGT && !v.isMaxValue()) {
                        return match_pred(llvm::CmpInst::ICMP_ULT, x, llvm::ConstantInt::get(ty, v + 1));
                    }
                    if (p == llvm::CmpInst::ICMP_SLT && !v.isMinSignedValue()) {
                        return match_pred(llvm::CmpInst::ICMP_SGT, x, llvm::ConstantInt::get(ty, v - 1));
                    }
                    if (p == llvm::CmpInst::ICMP_SGT && !v.isMaxSignedValue()) {
                        return match_pred(llvm::CmpInst::ICMP_SLT, x, llvm::ConstantInt::get(ty, v + 1));
                    }
                }
                return nullptr;
            };
            if (const auto *ci = llvm::dyn_cast< llvm::ConstantInt >(rhs)) {
                if (auto *found = try_const_equiv(predicate, lhs, ci, false)) {
                    return { Read(found, *reuse), false };
                }
            }
            if (!allow_negated) {
                return { nullptr, false };
            }
            const auto inv = llvm::CmpInst::getInversePredicate(predicate);
            if (auto *found = match_pred(inv, lhs, rhs)) {
                return { Read(found, *reuse), true };
            }
            if (const auto *ci = llvm::dyn_cast< llvm::ConstantInt >(rhs)) {
                if (auto *found = try_const_equiv(predicate, lhs, ci, true)) {
                    return { Read(found, *reuse), true };
                }
            }
            return { nullptr, false };
        }

        // Try to match or emit an `icmp` at a narrower width when both operands are
        // lossless extensions (or an extension and an in-range constant), so CoBRA
        // reuses dominating narrow comparisons like `icmp eq i16 %chunk, 0` instead of
        // duplicating wide `zext` + `icmp eq i64` SSA values.
        //
        // Never erase bypassed casts mid-reconstruction: they may still be referenced
        // by `SubtreeMemo::built` (UAF) or identical (`za == zb`, double-free). Dead
        // newly-created instructions are swept once after `Reconstruct` completes.
        llvm::Value *EmitCompare(
            llvm::CmpInst::Predicate predicate, llvm::Value *lhs, llvm::Value *rhs,
            llvm::IRBuilder<> &builder, const char *name, IrReuse *reuse, SubtreeMemo *memo
        ) {
            NarrowCompareOperands(predicate, lhs, rhs);
            if (auto [found, neg] = FindExistingCompare(predicate, lhs, rhs, reuse, false);
                found != nullptr && !neg)
            {
                return found;
            }
            return Built(builder.CreateICmp(predicate, lhs, rhs, name), reuse, memo);
        }

        llvm::Value *EmitSelect(
            llvm::Value *cond, llvm::Value *then_value, llvm::Value *else_value,
            llvm::IRBuilder<> &builder, const char *name, IrReuse *reuse, SubtreeMemo *memo
        ) {
            if (reuse != nullptr) {
                const auto matches = [&](const llvm::Instruction &inst) {
                    const auto *select = llvm::dyn_cast< llvm::SelectInst >(&inst);
                    return select != nullptr && select->getCondition() == cond
                        && select->getTrueValue() == then_value && select->getFalseValue() == else_value;
                };
                auto *found = FindReader(then_value, else_value, *reuse, matches);
                if (found == nullptr) {
                    found = FindReader(cond, nullptr, *reuse, matches);
                }
                if (found != nullptr) {
                    return Read(found, *reuse);
                }
            }
            return Built(builder.CreateSelect(cond, then_value, else_value, name), reuse, memo);
        }

        llvm::Value *MaterializeAtCandidateWidth(
            llvm::Value *value, llvm::IntegerType *target_ty, llvm::IRBuilder<> &builder,
            IrReuse *reuse, SubtreeMemo *memo
        ) {
            auto *value_ty = llvm::dyn_cast< llvm::IntegerType >(value->getType());
            if (value_ty == nullptr || value_ty == target_ty) {
                return value;
            }
            const auto opcode = value_ty->getBitWidth() < target_ty->getBitWidth()
                ? llvm::Instruction::ZExt
                : llvm::Instruction::Trunc;
            return EmitCast(opcode, value, target_ty, builder, "cobra.cast", reuse, memo);
        }

        // A node whose value is `low` where bit `bit` of `source` is clear and
        // `high` where it is set: `(x | -2) + 1` is `-1` or `0` by the low bit
        // of `x`, and so is everything computed from it and from constants.
        struct TwoValued
        {
            const Expr *source = nullptr;
            uint32_t bit       = 0;
            uint64_t low       = 0;
            uint64_t high      = 0;
        };

        // `kind` applied to two values, as `EvalExpr` does at `bitwidth`; nothing
        // for a kind that is not an operator of one or two values.
        std::optional< uint64_t >
        ApplyTo(Expr::Kind kind, uint64_t lhs, uint64_t rhs, uint64_t amount, uint32_t bitwidth) {
            const uint64_t mask = Bitmask(bitwidth);
            const auto signed_of = [&](uint64_t value) {
                return SignExtend(value, bitwidth);
            };
            switch (kind) {
                case Expr::Kind::kAdd:
                    return (lhs + rhs) & mask;
                case Expr::Kind::kMul:
                    return (lhs * rhs) & mask;
                case Expr::Kind::kAnd:
                    return lhs & rhs & mask;
                case Expr::Kind::kOr:
                    return (lhs | rhs) & mask;
                case Expr::Kind::kXor:
                    return (lhs ^ rhs) & mask;
                case Expr::Kind::kNot:
                    return ~lhs & mask;
                case Expr::Kind::kNeg:
                    return (0 - lhs) & mask;
                case Expr::Kind::kShr:
                    return amount >= bitwidth ? 0 : ((lhs & mask) >> amount);
                case Expr::Kind::kCmpEq:
                    return static_cast< uint64_t >((lhs & mask) == (rhs & mask));
                case Expr::Kind::kCmpUlt:
                    return static_cast< uint64_t >((lhs & mask) < (rhs & mask));
                case Expr::Kind::kCmpSlt:
                    return static_cast< uint64_t >(signed_of(lhs) < signed_of(rhs));
                default:
                    return std::nullopt;
            }
        }

        // `expr` read as one of two values picked by one bit (`TwoValued`), or
        // nothing. A node whose operands are constants or two-valued on the same
        // bit of the same source is two-valued on it too, the operator applied
        // to each side. Below those, a bit is read where it is the whole of what
        // varies: an `i1` leaf, `x & 2^i`, `x | ~2^i`, `(x >> s) & 2^i`, the top
        // bit `x >> (w - 1)`, and a comparison, which is its own 0 or 1.
        std::optional< TwoValued > ReadTwoValued(
            const Expr &expr, uint32_t bitwidth, const MBACandidate &candidate,
            const std::vector< uint32_t > &var_map
        ) {
            const uint64_t mask = Bitmask(bitwidth);
            if (expr.kind == Expr::Kind::kConstant) {
                return std::nullopt;
            }
            if (expr.kind == Expr::Kind::kVariable) {
                const uint32_t li = var_map.empty() ? expr.var_index : var_map[expr.var_index];
                if (li < candidate.leaf_values.size()
                    && candidate.leaf_values[li]->getType()->isIntegerTy(1))
                {
                    return TwoValued{ &expr, 0, 0, 1 };
                }
                return std::nullopt;
            }
            // From the operands.
            std::optional< TwoValued > shared;
            bool composes = true;
            std::vector< std::pair< uint64_t, uint64_t > > sides;
            for (const auto &child : expr.children) {
                if (child->kind == Expr::Kind::kConstant) {
                    sides.emplace_back(child->constant_val & mask, child->constant_val & mask);
                    continue;
                }
                auto read = ReadTwoValued(*child, bitwidth, candidate, var_map);
                if (!read
                    || (shared
                        && (shared->bit != read->bit || !ExprStructurallyEqual(*shared->source, *read->source))))
                {
                    composes = false;
                    break;
                }
                shared = read;
                sides.emplace_back(read->low, read->high);
            }
            if (composes && shared) {
                const uint64_t lhs_low  = sides[0].first;
                const uint64_t lhs_high = sides[0].second;
                const uint64_t rhs_low  = sides.size() > 1 ? sides[1].first : 0;
                const uint64_t rhs_high = sides.size() > 1 ? sides[1].second : 0;
                const auto low  = ApplyTo(expr.kind, lhs_low, rhs_low, expr.constant_val, bitwidth);
                const auto high = ApplyTo(expr.kind, lhs_high, rhs_high, expr.constant_val, bitwidth);
                if (low && high) {
                    return TwoValued{ shared->source, shared->bit, *low, *high };
                }
                return std::nullopt;
            }
            // A bit read whole.
            if (IsComparison(expr.kind)) {
                return TwoValued{ &expr, 0, 0, 1 };
            }
            if (expr.kind == Expr::Kind::kShr && expr.constant_val + 1 == bitwidth) {
                return TwoValued{ expr.children[0].get(), bitwidth - 1, 0, 1 };
            }
            if ((expr.kind == Expr::Kind::kAnd || expr.kind == Expr::Kind::kOr) && expr.children.size() == 2) {
                for (unsigned side = 0; side < 2; ++side) {
                    const auto &constant = *expr.children[side];
                    if (constant.kind != Expr::Kind::kConstant) {
                        continue;
                    }
                    const uint64_t c    = constant.constant_val & mask;
                    const uint64_t kept = expr.kind == Expr::Kind::kAnd ? c : ~c & mask;
                    if (kept == 0 || (kept & (kept - 1)) != 0) {
                        continue;
                    }
                    uint32_t bit        = static_cast< uint32_t >(std::countr_zero(kept));
                    const Expr *source  = expr.children[1 - side].get();
                    bool flipped        = false;
                    // Peel bitwise complement / constant XOR around the extracted bit
                    // (e.g. `((x >> 30) ^ -1) & 1` -> bit 30 of `x`, inverted).
                    for (;;) {
                        if (source->kind == Expr::Kind::kNot && source->children.size() == 1) {
                            flipped = !flipped;
                            source  = source->children[0].get();
                        } else if (source->kind == Expr::Kind::kXor && source->children.size() == 2) {
                            if (source->children[0]->kind == Expr::Kind::kConstant) {
                                if (((source->children[0]->constant_val & mask) & kept) != 0) {
                                    flipped = !flipped;
                                }
                                source = source->children[1].get();
                            } else if (source->children[1]->kind == Expr::Kind::kConstant) {
                                if (((source->children[1]->constant_val & mask) & kept) != 0) {
                                    flipped = !flipped;
                                }
                                source = source->children[0].get();
                            } else {
                                break;
                            }
                        } else {
                            break;
                        }
                    }
                    if (source->kind == Expr::Kind::kShr && source->children.size() == 1
                        && source->constant_val < bitwidth && bit + source->constant_val < bitwidth)
                    {
                        bit += static_cast< uint32_t >(source->constant_val);
                        source = source->children[0].get();
                    }
                    uint64_t low  = expr.kind == Expr::Kind::kAnd ? 0 : c;
                    uint64_t high = expr.kind == Expr::Kind::kAnd ? kept : mask;
                    if (flipped) {
                        std::swap(low, high);
                    }
                    return TwoValued{ source, bit, low, high };
                }
            }
            return std::nullopt;
        }

        // How many operators `expr` holds, constants and variables aside.
        uint32_t Operators(const Expr &expr) {
            if (expr.kind == Expr::Kind::kConstant || expr.kind == Expr::Kind::kVariable) {
                return 0;
            }
            uint32_t count = 1;
            for (const auto &child : expr.children) {
                count += Operators(*child);
            }
            return count;
        }

    } // namespace

    namespace {
        llvm::Value *ReconstructNode(
            const Expr &expr, const MBACandidate &candidate, llvm::IRBuilder<> &builder,
            const std::vector< uint32_t > &var_map, LeafSupply *leaves, IrReuse *reuse,
            bool condition_forms, bool two_valued, uint32_t width, SubtreeMemo *memo
        );

        llvm::Value *Reconstruct(
            const Expr &expr, const MBACandidate &candidate, llvm::IRBuilder<> &builder,
            const std::vector< uint32_t > &var_map, LeafSupply *leaves, IrReuse *reuse,
            bool condition_forms, bool two_valued, uint32_t width, SubtreeMemo *memo
        ) {
            if (memo == nullptr || expr.kind == Expr::Kind::kConstant) {
                return ReconstructNode(expr, candidate, builder, var_map, leaves, reuse, condition_forms, two_valued, width, memo);
            }
            const size_t hash = std::hash< Expr >{}(expr);
            const auto range  = memo->built.equal_range(hash);
            for (auto it = range.first; it != range.second; ++it) {
                if (ExprStructurallyEqual(*it->second.first, expr)) {
                    return it->second.second;
                }
            }
            auto *value = ReconstructNode(expr, candidate, builder, var_map, leaves, reuse, condition_forms, two_valued, width, memo);
            memo->built.emplace(hash, std::make_pair(&expr, value));
            return value;
        }
    } // namespace

    llvm::Value *ReconstructIr(
        const Expr &expr, const MBACandidate &candidate, llvm::IRBuilder<> &builder,
        const std::vector< uint32_t > &var_map, LeafSupply *leaves, IrReuse *reuse,
        bool condition_forms, bool two_valued_selects, uint32_t build_width
    ) {
        (void) condition_forms;
        SubtreeMemo memo;
        memo.root_expr = &expr;
        // Always enable intra-rewrite CSE (`&memo`) and canonical condition/sub/sext/select
        // lowering so rewrites match existing dominating SSA values and never duplicate
        // shared subexpressions.
        llvm::Value *result = Reconstruct(
            expr, candidate, builder, var_map, leaves, reuse, /*condition_forms=*/true, two_valued_selects,
            build_width, &memo
        );
        // Sweep newly created instructions made dead by post-construction narrowing
        // (e.g., `EmitCompare::try_narrow` bypassing freshly materialized `zext`/`sext`)
        // now that `memo.built` will never be consulted again.
        memo.built.clear();
        for (bool progress = true; progress;) {
            progress = false;
            llvm::SmallVector< llvm::Instruction *, 8 > dead;
            for (llvm::Instruction *inst : memo.own_created) {
                if (inst != result && inst->use_empty()) {
                    dead.push_back(inst);
                }
            }
            for (llvm::Instruction *inst : dead) {
                memo.own_created.erase(inst);
                if (reuse != nullptr) {
                    reuse->created.erase(inst);
                }
                inst->eraseFromParent();
                progress = true;
            }
        }
        if (reuse != nullptr && !reuse->reused.empty()) {
            llvm::SmallPtrSet< const llvm::Value *, 32 > live;
            llvm::SmallVector< const llvm::Value *, 32 > work{ result };
            while (!work.empty()) {
                const llvm::Value *v = work.pop_back_val();
                if (v == nullptr || !live.insert(v).second) {
                    continue;
                }
                if (const auto *inst = llvm::dyn_cast< llvm::Instruction >(v);
                    inst != nullptr && memo.own_created.contains(const_cast< llvm::Instruction * >(inst)))
                {
                    for (const llvm::Value *op : inst->operands()) {
                        work.push_back(op);
                    }
                }
            }
            llvm::erase_if(reuse->reused, [&](llvm::Instruction *inst) {
                if (!live.contains(inst)) {
                    reuse->seen.erase(inst);
                    return true;
                }
                return false;
            });
        }
        return result;
    }

    namespace {
    llvm::Value *ReconstructNode(
        const Expr &expr, const MBACandidate &candidate, llvm::IRBuilder<> &builder,
        const std::vector< uint32_t > &var_map, LeafSupply *leaves, IrReuse *reuse,
        bool condition_forms, bool two_valued, uint32_t width, SubtreeMemo *memo
    ) {
        auto *int_ty = builder.getIntNTy(width != 0 ? width : candidate.bitwidth);
        const auto leaf_value = [&](uint32_t index) -> llvm::Value * {
            if (leaves == nullptr) {
                return candidate.leaf_values[index];
            }
            if (leaves->freeze_on_use[index]) {
                auto *frozen = builder.CreateFreeze(leaves->values[index], "cobra.freeze");
                if (auto *inst = llvm::dyn_cast< llvm::Instruction >(frozen)) {
                    if (reuse != nullptr) {
                        reuse->created.insert(inst);
                    }
                    if (memo != nullptr) {
                        memo->own_created.insert(inst);
                    }
                }
                leaves->values[index]        = frozen;
                leaves->freeze_on_use[index] = false;
            }
            return leaves->values[index];
        };
        const auto child = [&](unsigned index) {
            return Reconstruct(
                *expr.children[index], candidate, builder, var_map, leaves, reuse, condition_forms, two_valued, width, memo
            );
        };
        const auto build = [&](const Expr &node) {
            return Reconstruct(node, candidate, builder, var_map, leaves, reuse, condition_forms, two_valued, width, memo);
        };
        // A comparison as the `i1` it is, returning `{value, flipped}` so a caller
        // emitting a `select` can reuse an existing dominating negated `icmp` by
        // swapping its arms at zero extra instruction cost.
        const auto condition_with_flip =
            [&](const Expr &node, bool allow_negated_reuse) -> std::pair< llvm::Value *, bool > {
            const Expr *cmp = &node;
            bool inverted   = false;
            if (node.kind == Expr::Kind::kXor && node.children.size() == 2) {
                for (unsigned side = 0; side < 2; ++side) {
                    const auto &other = *node.children[1 - side];
                    if (IsComparison(node.children[side]->kind) && other.kind == Expr::Kind::kConstant
                        && other.constant_val == 1)
                    {
                        cmp      = node.children[side].get();
                        inverted = true;
                    }
                }
            }
            if (!IsComparison(cmp->kind)) {
                return { nullptr, false };
            }
            auto predicate = cmp->kind == Expr::Kind::kCmpEq ? llvm::CmpInst::ICMP_EQ
                : cmp->kind == Expr::Kind::kCmpUlt           ? llvm::CmpInst::ICMP_ULT
                                                             : llvm::CmpInst::ICMP_SLT;
            if (inverted) {
                predicate = llvm::CmpInst::getInversePredicate(predicate);
            }
            auto *lhs = build(*cmp->children[0]);
            auto *rhs = build(*cmp->children[1]);
            if (allow_negated_reuse && reuse != nullptr) {
                llvm::Value *nl = lhs;
                llvm::Value *nr = rhs;
                NarrowCompareOperands(predicate, nl, nr);
                if (auto [found, neg] = FindExistingCompare(predicate, nl, nr, reuse, true);
                    found != nullptr)
                {
                    return { found, neg };
                }
            }
            return { EmitCompare(predicate, lhs, rhs, builder, "cobra.cond", reuse, memo), false };
        };
        // A sub-expression that is one of two values picked by one bit
        // (`two_valued_selects`), as the `select` of the two on that bit, where
        // that costs no more than the operators between the bit and the value.
        if (two_valued) {
            if (const auto read = ReadTwoValued(expr, int_ty->getBitWidth(), candidate, var_map)) {
                const uint32_t width = int_ty->getBitWidth();
                const bool compares  = IsComparison(read->source->kind);
                uint32_t i1_leaf_idx = UINT32_MAX;
                if (read->bit == 0 && read->source->kind == Expr::Kind::kVariable) {
                    const uint32_t li = var_map.empty() ? read->source->var_index
                                                        : var_map[read->source->var_index];
                    if (li < candidate.leaf_values.size()
                        && candidate.leaf_values[li]->getType()->isIntegerTy(1))
                    {
                        i1_leaf_idx = li;
                    }
                }
                const bool is_i1_leaf = i1_leaf_idx != UINT32_MAX;
                uint32_t narrow_bit0_leaf_idx = UINT32_MAX;
                if (!is_i1_leaf && read->bit == 0 && read->source->kind == Expr::Kind::kVariable) {
                    const uint32_t li = var_map.empty() ? read->source->var_index
                                                        : var_map[read->source->var_index];
                    if (li < candidate.leaf_values.size()
                        && candidate.leaf_values[li]->getType()->isIntegerTy()
                        && candidate.leaf_values[li]->getType()->getIntegerBitWidth() < width)
                    {
                        narrow_bit0_leaf_idx = li;
                    }
                }
                const bool is_narrow_bit0_leaf = narrow_bit0_leaf_idx != UINT32_MAX;
                // Past what both build - the source's operands - the arithmetic
                // spells the operators above the source (and a comparison as an
                // `icmp` widened); the `select` spells the test of the bit and the
                // pick.
                const uint32_t written = Operators(expr) - Operators(*read->source) + (compares ? 2 : 0);
                const uint32_t test    = is_i1_leaf ? 0
                    : (compares || read->bit == 0 || read->bit + 1 == width ? 1 : 2);
                const uint32_t spelled = test + 1;
                // Two values one bit apart are already all a reader learns from
                // the known bits of the arithmetic, and `0` and `-1` from its
                // range; the `select` is for the rest, and a `select` LLVM has no
                // need of is one more instruction its folds have to see through.
                // When the source is already an `icmp` or `i1` leaf, however, only
                // `{0, 1}` and `{0, -1}` (which lower to a single `zext`/`sext`)
                // beat a `select`. Similarly, when a narrow integer leaf would need
                // `zext + mask + mul + add` (`written >= 3`), `trunc to i1 + select`
                // (2 ops) strictly beats the widened arithmetic even for 1-bit-apart
                // constants.
                const uint64_t apart = read->low ^ read->high;
                const bool is_direct_ext =
                    read->low == 0 && (read->high == 1 || read->high == Bitmask(width));
                const bool is_ext_pair =
                    is_direct_ext
                    || (read->high == 0 && (read->low == 1 || read->low == Bitmask(width)));
                // For an `icmp`, inverting its predicate still yields a single `zext`/`sext`.
                // For an opaque `i1` leaf, only `{low=0, high=1/-1}` lowers to a single
                // `zext`/`sext`; `{low=1/-1, high=0}` needs `select` to avoid `zext ^ 1`.
                const bool readable = compares ? is_ext_pair
                    : is_i1_leaf               ? is_direct_ext
                    : (is_narrow_bit0_leaf && written >= 3 && !is_ext_pair)
                        ? false
                        : (std::popcount(apart) < 2
                           || ((read->low == 0 || read->high == 0)
                               && apart == Bitmask(width)));
                // Even for `{0, 1}` / `{0, -1}` on a middle bit (e.g. `-((x >> 30) & 1)`),
                // if the function already holds a dominating `(x & (1 << bit)) ==/!= 0`
                // comparison, reusing that `icmp` emits a single `select`/`zext`/`sext`
                // (1 instruction instead of shift + mask + neg).
                if (readable && !compares && !is_i1_leaf && reuse != nullptr && read->bit != 0
                    && read->bit + 1 < width && is_ext_pair)
                {
                    auto *source = build(*read->source);
                    auto *mask_c = llvm::ConstantInt::get(int_ty, uint64_t{ 1 } << read->bit);
                    auto *existing_mask = FindReader(source, mask_c, *reuse, [&](const llvm::Instruction &inst) {
                        return inst.getOpcode() == llvm::Instruction::And
                            && ((inst.getOperand(0) == source && inst.getOperand(1) == mask_c)
                                || (inst.getOperand(1) == source && inst.getOperand(0) == mask_c));
                    });
                    if (existing_mask != nullptr) {
                        auto *zero_c = llvm::ConstantInt::get(int_ty, 0);
                        if (auto [cmp_val, neg] =
                                FindExistingCompare(llvm::CmpInst::ICMP_NE, existing_mask, zero_c, reuse, true);
                            cmp_val != nullptr)
                        {
                            const uint64_t t_val = neg ? read->low : read->high;
                            const uint64_t f_val = neg ? read->high : read->low;
                            if (f_val == 0 && t_val == 1) {
                                return EmitCast(
                                    llvm::Instruction::ZExt, cmp_val, int_ty, builder, "cobra.pick", reuse, memo
                                );
                            }
                            if (f_val == 0 && t_val == Bitmask(width)) {
                                return EmitCast(
                                    llvm::Instruction::SExt, cmp_val, int_ty, builder, "cobra.pick", reuse, memo
                                );
                            }
                            return EmitSelect(
                                cmp_val, llvm::ConstantInt::get(int_ty, t_val),
                                llvm::ConstantInt::get(int_ty, f_val), builder, "cobra.pick", reuse, memo
                            );
                        }
                    }
                }
                if (!readable && spelled <= written) {
                    llvm::Value *bit = nullptr;
                    bool flipped     = false;
                    if (is_i1_leaf) {
                        bit = leaf_value(i1_leaf_idx);
                    } else if (is_narrow_bit0_leaf) {
                        bit = EmitCast(
                            llvm::Instruction::Trunc, leaf_value(narrow_bit0_leaf_idx),
                            builder.getInt1Ty(), builder, "cobra.bit", reuse, memo
                        );
                    } else if (compares) {
                        std::tie(bit, flipped) = condition_with_flip(*read->source, true);
                    } else {
                        auto *source = build(*read->source);
                        if (read->bit + 1 == width) {
                            auto *zero_c = llvm::ConstantInt::get(int_ty, 0);
                            if (auto [found, neg] =
                                    FindExistingCompare(llvm::CmpInst::ICMP_SLT, source, zero_c, reuse, true);
                                found != nullptr)
                            {
                                bit     = found;
                                flipped = neg;
                            } else {
                                bit = EmitCompare(
                                    llvm::CmpInst::ICMP_SLT, source, zero_c, builder, "cobra.bit", reuse, memo
                                );
                            }
                        } else if (read->bit == 0) {
                            bit = EmitCast(
                                llvm::Instruction::Trunc, source, builder.getInt1Ty(), builder, "cobra.bit", reuse, memo
                            );
                        } else {
                            auto *masked = EmitBinary(
                                llvm::Instruction::And, source,
                                llvm::ConstantInt::get(int_ty, uint64_t{ 1 } << read->bit), builder, "cobra.bit", reuse, memo
                            );
                            auto *zero_c = llvm::ConstantInt::get(int_ty, 0);
                            if (auto [found, neg] =
                                    FindExistingCompare(llvm::CmpInst::ICMP_NE, masked, zero_c, reuse, true);
                                found != nullptr)
                            {
                                bit     = found;
                                flipped = neg;
                            } else {
                                bit = EmitCompare(
                                    llvm::CmpInst::ICMP_NE, masked, zero_c, builder, "cobra.bit", reuse, memo
                                );
                            }
                        }
                    }
                    if (bit != nullptr) {
                        const uint64_t t_val = flipped ? read->low : read->high;
                        const uint64_t f_val = flipped ? read->high : read->low;
                        return EmitSelect(
                            bit, llvm::ConstantInt::get(int_ty, t_val),
                            llvm::ConstantInt::get(int_ty, f_val), builder, "cobra.pick", reuse, memo
                        );
                    }
                }
            }
        }

        switch (expr.kind) {
            case Expr::Kind::kConstant:
                // Reduced to the width first: the expression may hold a
                // constant wider than it, which `ConstantInt::get` truncates
                // only on request in newer LLVM.
                return llvm::ConstantInt::get(
                    int_ty, expr.constant_val & Bitmask(int_ty->getBitWidth())
                );

            case Expr::Kind::kVariable: {
                uint32_t leaf_idx = expr.var_index;
                if (!var_map.empty()) {
                    leaf_idx = var_map[expr.var_index];
                }
                return MaterializeAtCandidateWidth(leaf_value(leaf_idx), int_ty, builder, reuse, memo);
            }

            case Expr::Kind::kAdd: {
                // Recognize sign-extension lowering `((x & Bitmask(w)) ^ 2^(w-1)) + (-2^(w-1))`
                // and `((zext i{w} v) ^ 2^(w-1)) + (-2^(w-1))` and emit a single `sext`
                // instead of `zext + xor + add` (3 ops -> 1 op).
                if (condition_forms) {
                    const uint32_t out_w = int_ty->getBitWidth();
                    const uint64_t out_m = Bitmask(out_w);
                    for (unsigned side = 0; side < 2; ++side) {
                        const auto &c_node = *expr.children[side];
                        const auto &x_node = *expr.children[1 - side];
                        if (c_node.kind != Expr::Kind::kConstant
                            || x_node.kind != Expr::Kind::kXor || x_node.children.size() != 2)
                        {
                            continue;
                        }
                        const uint64_t neg_sign = c_node.constant_val & out_m;
                        const uint64_t sign     = (0ULL - neg_sign) & out_m;
                        if (sign < 2 || !std::has_single_bit(sign)) {
                            continue;
                        }
                        const uint32_t src_w = static_cast< uint32_t >(std::countr_zero(sign)) + 1;
                        if (src_w >= out_w) {
                            continue;
                        }
                        const Expr *xor_inner = nullptr;
                        for (unsigned xs = 0; xs < 2; ++xs) {
                            if (x_node.children[xs]->kind == Expr::Kind::kConstant
                                && (x_node.children[xs]->constant_val & out_m) == sign)
                            {
                                xor_inner = x_node.children[1 - xs].get();
                                break;
                            }
                        }
                        if (xor_inner == nullptr) {
                            continue;
                        }
                        const Expr *sext_src = nullptr;
                        if (xor_inner->kind == Expr::Kind::kVariable) {
                            const uint32_t li = var_map.empty() ? xor_inner->var_index
                                                                : var_map[xor_inner->var_index];
                            if (li < candidate.leaf_values.size()
                                && candidate.leaf_values[li]->getType()->isIntegerTy(src_w))
                            {
                                return EmitCast(
                                    llvm::Instruction::SExt, leaf_value(li), int_ty, builder,
                                    "cobra.sext", reuse, memo
                                );
                            }
                        } else if (xor_inner->kind == Expr::Kind::kAnd
                                   && xor_inner->children.size() == 2)
                        {
                            const uint64_t src_mask = Bitmask(src_w);
                            for (unsigned ms = 0; ms < 2; ++ms) {
                                if (xor_inner->children[ms]->kind == Expr::Kind::kConstant
                                    && (xor_inner->children[ms]->constant_val & out_m) == src_mask)
                                {
                                    sext_src = xor_inner->children[1 - ms].get();
                                    break;
                                }
                            }
                        }
                        if (sext_src != nullptr) {
                            if (sext_src->kind == Expr::Kind::kVariable) {
                                const uint32_t li = var_map.empty() ? sext_src->var_index
                                                                    : var_map[sext_src->var_index];
                                if (li < candidate.leaf_values.size()
                                    && candidate.leaf_values[li]->getType()->isIntegerTy(src_w))
                                {
                                    return EmitCast(
                                        llvm::Instruction::SExt, leaf_value(li), int_ty, builder,
                                        "cobra.sext", reuse, memo
                                    );
                                }
                            }
                            if (src_w == 8 || src_w == 16 || src_w == 32) {
                                auto *wide_v = build(*sext_src);
                                llvm::Value *narrow_v = nullptr;
                                if (auto *z = llvm::dyn_cast< llvm::ZExtInst >(wide_v);
                                    z != nullptr && z->getOperand(0)->getType()->isIntegerTy(src_w))
                                {
                                    narrow_v = z->getOperand(0);
                                } else {
                                    narrow_v = EmitCast(
                                        llvm::Instruction::Trunc, wide_v, builder.getIntNTy(src_w),
                                        builder, "cobra.trunc", reuse, memo
                                    );
                                }
                                return EmitCast(
                                    llvm::Instruction::SExt, narrow_v, int_ty, builder,
                                    "cobra.sext", reuse, memo
                                );
                            }
                        }
                    }
                }
                // `x + -y` is `x - y`, the way the IR writes it (and a
                // constant minus a value with it).
                if (condition_forms) {
                    for (unsigned side = 0; side < 2; ++side) {
                        if (expr.children[side]->kind == Expr::Kind::kNeg) {
                            auto *minuend    = build(*expr.children[1 - side]);
                            auto *subtrahend = build(*expr.children[side]->children[0]);
                            return EmitBinary(
                                llvm::Instruction::Sub, minuend, subtrahend, builder, "cobra.sub", reuse, memo
                            );
                        }
                    }
                }
                auto *lhs = child(0);
                auto *rhs = child(1);
                return EmitBinary(llvm::Instruction::Add, lhs, rhs, builder, "cobra.add", reuse, memo);
            }
            case Expr::Kind::kMul: {
                const uint32_t width = int_ty->getBitWidth();
                const uint64_t wmask = Bitmask(width);
                for (unsigned side = 0; side < 2; ++side) {
                    if (expr.children[side]->kind == Expr::Kind::kConstant) {
                        const uint64_t c = expr.children[side]->constant_val & wmask;
                        if (c == 0) {
                            return llvm::ConstantInt::get(int_ty, 0);
                        }
                        if (c == 1) {
                            return child(1 - side);
                        }
                        break;
                    }
                }
                auto *lhs = child(0);
                auto *rhs = child(1);
                return EmitBinary(llvm::Instruction::Mul, lhs, rhs, builder, "cobra.mul", reuse, memo);
            }
            // A mask on a leaf that only says what the leaf's known bits already
            // say is the tree's own reading of the leaf (`LeafBits`), not part of
            // the answer: emitted, it would be an instruction InstCombine removes
            // and the rewrite priced one higher than it is.
            case Expr::Kind::kAnd:
            case Expr::Kind::kOr: {
                const auto implied = [&](unsigned variable, unsigned constant) -> llvm::Value * {
                    const auto &leaf = *expr.children[variable];
                    const auto &mask = *expr.children[constant];
                    if (leaf.kind != Expr::Kind::kVariable || mask.kind != Expr::Kind::kConstant) {
                        return nullptr;
                    }
                    uint32_t leaf_idx = leaf.var_index;
                    if (!var_map.empty()) {
                        leaf_idx = var_map[leaf.var_index];
                    }
                    if (leaf_idx >= candidate.leaf_values.size()) {
                        return nullptr;
                    }
                    const uint64_t width = Bitmask(int_ty->getBitWidth());
                    // What may be relied on is what holds of the value the
                    // rewrite reads, now - not what the tree was read under.
                    // The proof covers the leaf masked by its known bits, which
                    // is the leaf itself only while those bits hold. A leaf the
                    // rewrite freezes because it may be poison holds any value
                    // once frozen, so its known bits say nothing about it; and
                    // a rewrite earlier in the run, exact only on the bits its
                    // readers look at, may have changed the leaf in bits this
                    // tree's facts were about. So the facts are read again, and
                    // none are read for a frozen leaf.
                    LeafBits bits;
                    auto *value       = candidate.leaf_values[leaf_idx];
                    const bool frozen = leaves != nullptr
                        && (leaves->freeze_on_use[leaf_idx] || leaves->values[leaf_idx] != value);
                    if (!frozen && value->getType()->isIntegerTy()
                        && value->getType()->getIntegerBitWidth() <= 64)
                    {
                        const llvm::KnownBits known = llvm::computeKnownBits(
                            value, builder.GetInsertBlock()->getModule()->getDataLayout()
                        );
                        bits.zero = known.Zero.getZExtValue() & width;
                        bits.one  = known.One.getZExtValue() & width;
                    }
                    // The bits above a narrow leaf's own width are known zero
                    // too - `NarrowWidth` masks them wherever the leaf is read,
                    // which is why `LeafBitsOf` leaves them out as "not news" -
                    // so a mask that only keeps those bits clear says nothing
                    // either, and emitting it would price the answer one
                    // instruction higher than it is. That holds of a frozen
                    // leaf too: it is frozen at its own width and then
                    // zero-extended.
                    uint64_t zero = bits.zero;
                    if (leaf_idx < candidate.leaf_widths.size()) {
                        if (const auto own = candidate.leaf_widths[leaf_idx]; own != 0) {
                            zero |= ~((own >= 64 ? ~uint64_t{ 0 } : (uint64_t{ 1 } << own) - 1)) & width;
                        }
                    }
                    const bool redundant = expr.kind == Expr::Kind::kAnd
                        ? ((~zero & width) & ~mask.constant_val) == 0
                        : (mask.constant_val & width & ~bits.one) == 0;
                    return redundant ? child(variable) : nullptr;
                };
                if (auto *leaf = implied(0, 1)) {
                    return leaf;
                }
                if (auto *leaf = implied(1, 0)) {
                    return leaf;
                }
                auto *lhs = child(0);
                auto *rhs = child(1);
                // Drop redundant constant masks already implied by the built value's
                // known zero/one bits (e.g. `(zext i32 %x to i64) & 3` when `%x` is
                // already known `< 4`, or `(a | b) | C` when `b` already has all
                // bits of `C` known 1). Frozen leaves materialize as `freeze`, whose
                // `computeKnownBits` conservatively leaves frozen bits unknown.
                if (int_ty->getBitWidth() <= 64) {
                    const uint64_t wmask = Bitmask(int_ty->getBitWidth());
                    // At the root of a direct full-width replacement, bits outside
                    // `candidate.demanded_mask` are don't-care (readers' poison flags
                    // are stripped by `CobraPass` for partial-bits rewrites), so a root
                    // mask that only constrains already-known or undemanded bits is
                    // redundant.
                    const uint64_t check_mask =
                        (memo != nullptr && &expr == memo->root_expr && width == 0
                         && candidate.sum_residual.empty()
                         && candidate.slice_extension == SliceExtension::kNone
                         && candidate.demanded_mask != 0)
                            ? (candidate.demanded_mask & wmask)
                            : wmask;
                    const auto redundant_mask = [&](llvm::Value *val, llvm::Value *cst) -> bool {
                        const auto *ci = llvm::dyn_cast< llvm::ConstantInt >(cst);
                        if (ci == nullptr || !val->getType()->isIntegerTy()
                            || val->getType()->getIntegerBitWidth() > 64)
                        {
                            return false;
                        }
                        const llvm::KnownBits known = llvm::computeKnownBits(
                            val, builder.GetInsertBlock()->getModule()->getDataLayout()
                        );
                        if (expr.kind == Expr::Kind::kAnd) {
                            const uint64_t z = known.Zero.getZExtValue() & wmask;
                            return (((~z & wmask) & ~ci->getZExtValue()) & check_mask) == 0;
                        }
                        const uint64_t o = known.One.getZExtValue() & wmask;
                        return ((ci->getZExtValue() & wmask & ~o) & check_mask) == 0;
                    };
                    if (redundant_mask(lhs, rhs)) {
                        return lhs;
                    }
                    if (redundant_mask(rhs, lhs)) {
                        return rhs;
                    }
                }
                return expr.kind == Expr::Kind::kAnd
                    ? EmitBinary(llvm::Instruction::And, lhs, rhs, builder, "cobra.and", reuse, memo)
                    : EmitBinary(llvm::Instruction::Or, lhs, rhs, builder, "cobra.or", reuse, memo);
            }
            case Expr::Kind::kXor: {
                // `B ^ ((A ^ B) & -c)` is how a `select` of a comparison is read
                // (`BuildExprFromIRImpl`): built as the `select` it was.
                if (condition_forms) {
                    for (unsigned side = 0; side < 2; ++side) {
                        const auto &other  = *expr.children[side];
                        const auto &masked = *expr.children[1 - side];
                        if (masked.kind != Expr::Kind::kAnd) {
                            continue;
                        }
                        for (unsigned mside = 0; mside < 2; ++mside) {
                            const auto &diff = *masked.children[mside];
                            const auto &neg  = *masked.children[1 - mside];
                            if (diff.kind != Expr::Kind::kXor || neg.kind != Expr::Kind::kNeg) {
                                continue;
                            }
                            for (unsigned dside = 0; dside < 2; ++dside) {
                                if (!ExprStructurallyEqual(*diff.children[1 - dside], other)) {
                                    continue;
                                }
                                auto [cond, flipped] = condition_with_flip(*neg.children[0], true);
                                if (cond == nullptr) {
                                    continue;
                                }
                                auto *then_value = build(*diff.children[dside]);
                                auto *else_value = build(other);
                                if (flipped) {
                                    std::swap(then_value, else_value);
                                }
                                return EmitSelect(cond, then_value, else_value, builder, "cobra.select", reuse, memo);
                            }
                        }
                    }
                    if (auto [flipped_cmp, neg] = condition_with_flip(expr, two_valued);
                        flipped_cmp != nullptr)
                    {
                        if (neg) {
                            return EmitSelect(
                                flipped_cmp, llvm::ConstantInt::get(int_ty, 0),
                                llvm::ConstantInt::get(int_ty, 1), builder, "cobra.condsel", reuse, memo
                            );
                        }
                        return EmitCast(llvm::Instruction::ZExt, flipped_cmp, int_ty, builder, "cobra.condext", reuse, memo);
                    }
                }
                auto *lhs = child(0);
                auto *rhs = child(1);
                return EmitBinary(llvm::Instruction::Xor, lhs, rhs, builder, "cobra.xor", reuse, memo);
            }
            // A comparison yields 0 or 1, so the i1 is widened back to the
            // candidate width to keep every node in the tree the same type.
            case Expr::Kind::kCmpEq:
            case Expr::Kind::kCmpUlt:
            case Expr::Kind::kCmpSlt: {
                auto *lhs = child(0);
                auto *rhs = child(1);
                const auto predicate = expr.kind == Expr::Kind::kCmpEq ? llvm::CmpInst::ICMP_EQ
                    : expr.kind == Expr::Kind::kCmpUlt                 ? llvm::CmpInst::ICMP_ULT
                                                                       : llvm::CmpInst::ICMP_SLT;
                if (two_valued && reuse != nullptr) {
                    llvm::Value *nl = lhs;
                    llvm::Value *nr = rhs;
                    NarrowCompareOperands(predicate, nl, nr);
                    if (auto [found, neg] = FindExistingCompare(predicate, nl, nr, reuse, true);
                        found != nullptr)
                    {
                        if (neg) {
                            return EmitSelect(
                                found, llvm::ConstantInt::get(int_ty, 0),
                                llvm::ConstantInt::get(int_ty, 1), builder, "cobra.cmpsel", reuse, memo
                            );
                        }
                        return EmitCast(llvm::Instruction::ZExt, found, int_ty, builder, "cobra.cmpext", reuse, memo);
                    }
                }
                const char *cname = expr.kind == Expr::Kind::kCmpEq ? "cobra.cmpeq"
                    : expr.kind == Expr::Kind::kCmpUlt              ? "cobra.cmpult"
                                                                    : "cobra.cmpslt";
                llvm::Value *cmp = EmitCompare(predicate, lhs, rhs, builder, cname, reuse, memo);
                return EmitCast(llvm::Instruction::ZExt, cmp, int_ty, builder, "cobra.cmpext", reuse, memo);
            }
            case Expr::Kind::kNot: {
                auto *operand = child(0);
                auto *neg_one = llvm::ConstantInt::getAllOnesValue(int_ty);
                return EmitBinary(llvm::Instruction::Xor, operand, neg_one, builder, "cobra.not", reuse, memo);
            }
            case Expr::Kind::kNeg: {
                if (condition_forms) {
                    const auto &negated = *expr.children[0];
                    if (negated.kind == Expr::Kind::kShr
                        && negated.constant_val + 1 == int_ty->getBitWidth())
                    {
                        auto *value  = build(*negated.children[0]);
                        auto *amount = llvm::ConstantInt::get(int_ty, negated.constant_val);
                        return EmitBinary(llvm::Instruction::AShr, value, amount, builder, "cobra.sign", reuse, memo);
                    }
                    if (auto [cmp, neg] = condition_with_flip(negated, two_valued); cmp != nullptr) {
                        if (neg) {
                            return EmitSelect(
                                cmp, llvm::ConstantInt::get(int_ty, 0),
                                llvm::ConstantInt::getAllOnesValue(int_ty), builder, "cobra.condsel",
                                reuse, memo
                            );
                        }
                        return EmitCast(llvm::Instruction::SExt, cmp, int_ty, builder, "cobra.condsext", reuse, memo);
                    }
                }
                auto *operand = child(0);
                auto *zero    = llvm::ConstantInt::get(int_ty, 0);
                return EmitBinary(llvm::Instruction::Sub, zero, operand, builder, "cobra.neg", reuse, memo);
            }
            case Expr::Kind::kShr: {
                auto *operand = child(0);
                // A shift by the width or more is 0 everywhere CoBRA reasons
                // about it (`ModShr`, the solver, the ring normal form); `lshr`
                // would make it poison instead, or wrap a huge amount around.
                if (expr.constant_val >= int_ty->getBitWidth()) {
                    return llvm::ConstantInt::get(int_ty, 0);
                }
                auto *amount  = llvm::ConstantInt::get(int_ty, expr.constant_val);
                return EmitBinary(llvm::Instruction::LShr, operand, amount, builder, "cobra.shr", reuse, memo);
            }
        }
        return nullptr; // unreachable
    }
    } // namespace

} // namespace cobra
