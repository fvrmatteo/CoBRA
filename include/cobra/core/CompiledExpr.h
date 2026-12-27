#pragma once

#include "cobra/core/Expr.h"

#include <cstddef>
#include <cstdint>
#include <vector>

namespace cobra {

    struct EvalInstr
    {
        Expr::Kind kind;
        uint64_t operand = 0;
    };

    struct CompiledExpr
    {
        uint32_t bitwidth = 64;
        uint64_t mask     = 0;
        uint32_t arity    = 0;
        size_t stack_size = 1;
        std::vector< EvalInstr > program;
    };

    CompiledExpr CompileExpr(const Expr &expr, uint32_t bitwidth);

    uint64_t EvalCompiledExpr(
        const CompiledExpr &compiled, const std::vector< uint64_t > &var_values,
        std::vector< uint64_t > &stack
    );

    // 8-lane SIMD-friendly batch evaluation. `var_lanes` is laid out in SoA order:
    // lane `k` (0..7) of variable `v` is at `var_lanes[v * 8 + k]`. `stack8` is
    // resized to at least `compiled.stack_size * 8` elements and reused across calls.
    void EvalCompiledExprBatch8(
        const CompiledExpr &compiled, const uint64_t *var_lanes,
        uint64_t out[8], std::vector< uint64_t > &stack8
    );

} // namespace cobra
