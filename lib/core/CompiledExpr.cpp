#include "cobra/core/CompiledExpr.h"
#include "cobra/core/BitWidth.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <vector>

namespace cobra {

    // EvalInstr captures only `kind` and a single `operand` derived from
    // `constant_val` or `var_index` — it is intentionally narrower than
    // Expr. CompileExpr therefore cannot reuse CloneExpr's field-copy
    // pattern. Adding a new field to Expr (see lib/core/Expr.cpp's
    // CloneExpr) requires explicit consideration of compiled-program
    // semantics here: pick a representation, extend EvalInstr, or
    // declare the new field unmaterialized.
    CompiledExpr CompileExpr(const Expr &expr, uint32_t bitwidth) {
        struct CompileFrame
        {
            const Expr *node;
            bool emit;
        };

        CompiledExpr compiled{
            .bitwidth   = bitwidth,
            .mask       = Bitmask(bitwidth),
            .arity      = 0,
            .stack_size = 1,
            .program    = {},
        };

        std::vector< CompileFrame > frames;
        frames.reserve(64);
        compiled.program.reserve(64);
        frames.push_back({ .node = &expr, .emit = false });

        while (!frames.empty()) {
            const CompileFrame frame = frames.back();
            frames.pop_back();

            const Expr &node = *frame.node;
            if (frame.emit) {
                compiled.program.push_back({ .kind = node.kind, .operand = node.constant_val });
                continue;
            }

            switch (node.kind) {
                case Expr::Kind::kConstant:
                    compiled.program.push_back(
                        { .kind = node.kind, .operand = node.constant_val & compiled.mask }
                    );
                    break;
                case Expr::Kind::kVariable:
                    compiled.arity = std::max(compiled.arity, node.var_index + 1);
                    compiled.program.push_back(
                        { .kind = node.kind, .operand = node.var_index }
                    );
                    break;
                case Expr::Kind::kNot:
                case Expr::Kind::kNeg:
                case Expr::Kind::kShr:
                    frames.push_back({ .node = &node, .emit = true });
                    frames.push_back({ .node = node.children[0].get(), .emit = false });
                    break;
                case Expr::Kind::kAdd:
                case Expr::Kind::kMul:
                case Expr::Kind::kAnd:
                case Expr::Kind::kOr:
                case Expr::Kind::kXor:
                case Expr::Kind::kCmpEq:
                case Expr::Kind::kCmpUlt:
                case Expr::Kind::kCmpSlt:
                    frames.push_back({ .node = &node, .emit = true });
                    frames.push_back({ .node = node.children[1].get(), .emit = false });
                    frames.push_back({ .node = node.children[0].get(), .emit = false });
                    break;
            }
        }

        size_t depth     = 0;
        size_t max_depth = 0;
        for (const auto &instr : compiled.program) {
            switch (instr.kind) {
                case Expr::Kind::kConstant:
                case Expr::Kind::kVariable:
                    ++depth;
                    max_depth = std::max(max_depth, depth);
                    break;
                case Expr::Kind::kNot:
                case Expr::Kind::kNeg:
                case Expr::Kind::kShr:
                    break;
                case Expr::Kind::kAdd:
                case Expr::Kind::kMul:
                case Expr::Kind::kAnd:
                case Expr::Kind::kOr:
                case Expr::Kind::kXor:
                case Expr::Kind::kCmpEq:
                case Expr::Kind::kCmpUlt:
                case Expr::Kind::kCmpSlt:
                    --depth;
                    break;
            }
        }
        compiled.stack_size = max_depth == 0 ? 1 : max_depth;
        return compiled;
    }

    uint64_t EvalCompiledExpr(
        const CompiledExpr &compiled, const std::vector< uint64_t > &var_values,
        std::vector< uint64_t > &stack
    ) {
        if (stack.size() < compiled.stack_size) { stack.resize(compiled.stack_size); }

        const uint64_t mask = compiled.mask;
        const uint32_t bw   = compiled.bitwidth;
        size_t sp           = 0;
        for (const auto &instr : compiled.program) {
            switch (instr.kind) {
                case Expr::Kind::kConstant:
                    stack[sp++] = instr.operand;
                    break;
                case Expr::Kind::kVariable:
                    stack[sp++] = var_values[static_cast< size_t >(instr.operand)] & mask;
                    break;
                case Expr::Kind::kNot:
                    stack[sp - 1] = (~stack[sp - 1]) & mask;
                    break;
                case Expr::Kind::kNeg:
                    stack[sp - 1] = (0ULL - stack[sp - 1]) & mask;
                    break;
                case Expr::Kind::kShr:
                    stack[sp - 1] = instr.operand >= bw ? 0ULL : ((stack[sp - 1] & mask) >> instr.operand);
                    break;
                case Expr::Kind::kAdd:
                    stack[sp - 2] = (stack[sp - 2] + stack[sp - 1]) & mask;
                    --sp;
                    break;
                case Expr::Kind::kMul:
                    stack[sp - 2] = (stack[sp - 2] * stack[sp - 1]) & mask;
                    --sp;
                    break;
                case Expr::Kind::kAnd:
                    stack[sp - 2] = (stack[sp - 2] & stack[sp - 1]) & mask;
                    --sp;
                    break;
                case Expr::Kind::kOr:
                    stack[sp - 2] = (stack[sp - 2] | stack[sp - 1]) & mask;
                    --sp;
                    break;
                case Expr::Kind::kXor:
                    stack[sp - 2] = (stack[sp - 2] ^ stack[sp - 1]) & mask;
                    --sp;
                    break;
                case Expr::Kind::kCmpEq:
                    stack[sp - 2] = ((stack[sp - 2] & mask) == (stack[sp - 1] & mask)) ? 1ULL : 0ULL;
                    --sp;
                    break;
                case Expr::Kind::kCmpUlt:
                    stack[sp - 2] = ((stack[sp - 2] & mask) < (stack[sp - 1] & mask)) ? 1ULL : 0ULL;
                    --sp;
                    break;
                case Expr::Kind::kCmpSlt:
                    stack[sp - 2] = ModCmpSlt(stack[sp - 2], stack[sp - 1], bw);
                    --sp;
                    break;
            }
        }

        return stack[sp - 1];
    }

    void EvalCompiledExprBatch8(
        const CompiledExpr &compiled, const uint64_t *var_lanes,
        uint64_t out[8], std::vector< uint64_t > &stack8
    ) {
        const size_t needed = compiled.stack_size * 8;
        if (stack8.size() < needed) { stack8.resize(needed); }

        uint64_t *const st  = stack8.data();
        const uint64_t mask = compiled.mask;
        const uint32_t bw   = compiled.bitwidth;
        size_t sp           = 0;
        for (const auto &instr : compiled.program) {
            switch (instr.kind) {
                case Expr::Kind::kConstant: {
                    uint64_t *dst    = st + (sp * 8);
                    const uint64_t c = instr.operand;
                    for (size_t k = 0; k < 8; ++k) { dst[k] = c; }
                    ++sp;
                    break;
                }
                case Expr::Kind::kVariable: {
                    uint64_t *dst       = st + (sp * 8);
                    const uint64_t *src = var_lanes + (static_cast< size_t >(instr.operand) * 8);
                    for (size_t k = 0; k < 8; ++k) { dst[k] = src[k] & mask; }
                    ++sp;
                    break;
                }
                case Expr::Kind::kNot: {
                    uint64_t *top = st + ((sp - 1) * 8);
                    for (size_t k = 0; k < 8; ++k) { top[k] = (~top[k]) & mask; }
                    break;
                }
                case Expr::Kind::kNeg: {
                    uint64_t *top = st + ((sp - 1) * 8);
                    for (size_t k = 0; k < 8; ++k) { top[k] = (0ULL - top[k]) & mask; }
                    break;
                }
                case Expr::Kind::kShr: {
                    uint64_t *top = st + ((sp - 1) * 8);
                    if (instr.operand >= bw) {
                        for (size_t k = 0; k < 8; ++k) { top[k] = 0ULL; }
                    } else {
                        const uint64_t sh = instr.operand;
                        for (size_t k = 0; k < 8; ++k) { top[k] = (top[k] & mask) >> sh; }
                    }
                    break;
                }
                case Expr::Kind::kAdd: {
                    uint64_t *lhs = st + ((sp - 2) * 8);
                    uint64_t *rhs = st + ((sp - 1) * 8);
                    for (size_t k = 0; k < 8; ++k) { lhs[k] = (lhs[k] + rhs[k]) & mask; }
                    --sp;
                    break;
                }
                case Expr::Kind::kMul: {
                    uint64_t *lhs = st + ((sp - 2) * 8);
                    uint64_t *rhs = st + ((sp - 1) * 8);
                    for (size_t k = 0; k < 8; ++k) { lhs[k] = (lhs[k] * rhs[k]) & mask; }
                    --sp;
                    break;
                }
                case Expr::Kind::kAnd: {
                    uint64_t *lhs = st + ((sp - 2) * 8);
                    uint64_t *rhs = st + ((sp - 1) * 8);
                    for (size_t k = 0; k < 8; ++k) { lhs[k] = (lhs[k] & rhs[k]) & mask; }
                    --sp;
                    break;
                }
                case Expr::Kind::kOr: {
                    uint64_t *lhs = st + ((sp - 2) * 8);
                    uint64_t *rhs = st + ((sp - 1) * 8);
                    for (size_t k = 0; k < 8; ++k) { lhs[k] = (lhs[k] | rhs[k]) & mask; }
                    --sp;
                    break;
                }
                case Expr::Kind::kXor: {
                    uint64_t *lhs = st + ((sp - 2) * 8);
                    uint64_t *rhs = st + ((sp - 1) * 8);
                    for (size_t k = 0; k < 8; ++k) { lhs[k] = (lhs[k] ^ rhs[k]) & mask; }
                    --sp;
                    break;
                }
                case Expr::Kind::kCmpEq: {
                    uint64_t *lhs = st + ((sp - 2) * 8);
                    uint64_t *rhs = st + ((sp - 1) * 8);
                    for (size_t k = 0; k < 8; ++k) {
                        lhs[k] = ((lhs[k] & mask) == (rhs[k] & mask)) ? 1ULL : 0ULL;
                    }
                    --sp;
                    break;
                }
                case Expr::Kind::kCmpUlt: {
                    uint64_t *lhs = st + ((sp - 2) * 8);
                    uint64_t *rhs = st + ((sp - 1) * 8);
                    for (size_t k = 0; k < 8; ++k) {
                        lhs[k] = ((lhs[k] & mask) < (rhs[k] & mask)) ? 1ULL : 0ULL;
                    }
                    --sp;
                    break;
                }
                case Expr::Kind::kCmpSlt: {
                    uint64_t *lhs = st + ((sp - 2) * 8);
                    uint64_t *rhs = st + ((sp - 1) * 8);
                    for (size_t k = 0; k < 8; ++k) {
                        lhs[k] = ModCmpSlt(lhs[k], rhs[k], bw);
                    }
                    --sp;
                    break;
                }
            }
        }
        const uint64_t *res = st + ((sp - 1) * 8);
        for (size_t k = 0; k < 8; ++k) { out[k] = res[k]; }
    }

} // namespace cobra
