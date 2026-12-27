; RUN: opt -load-pass-plugin=%cobra_pass -passes='cobra-simplify<verified;affine;wide-roots-shared;wide-roots-dominating;dying-cost;max-vars=4;timeout=5000>' -S %s | FileCheck %s
; COBRA_PARAMS: affine;wide-roots-shared;wide-roots-dominating;dying-cost;max-vars=4;timeout=5000

; Wide root (> max-vars leaves) over a shared cut with affine sum-group cancellation:
; `((u ^ v) + 87086248) - (w + 2 * (v & ~u))` simplifies to `u + 87086248 - v - w`.
; CHECK-LABEL: @wide_cut_sum_group(
; CHECK-NOT: xor i64 %u, %v
; CHECK-NOT: shl i64 %and, 1
; CHECK: add i64
; CHECK: sub i64
; CHECK: ret i64
define i64 @wide_cut_sum_group(i64 %a, i64 %b, i64 %c, i64 %d, i64 %e, i64 %v, i64 %w) {
  %s1 = add i64 %a, %b
  %s2 = add i64 %c, %d
  %s3 = add i64 %s1, %s2
  %u = add i64 %s3, %e
  %x = xor i64 %u, %v
  %nu = xor i64 %u, -1
  %and = and i64 %v, %nu
  %sh = shl i64 %and, 1
  %lhs = add i64 %x, 87086248
  %rhs = add i64 %w, %sh
  %res = sub i64 %lhs, %rhs
  ret i64 %res
}
