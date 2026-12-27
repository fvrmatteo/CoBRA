; RUN: opt -load-pass-plugin=%cobra_pass -passes='cobra-simplify<verified;families=semilinear+bitwise+ghost+lifting;dying-cost;subterms;affine;narrow-roots;two-valued-selects;bit-intrinsics;max-vars=16;min-ast-size=3;max-tree-nodes=48;timeout=5000>,dce' -S %s | FileCheck %s
; COBRA_PARAMS: families=semilinear+bitwise+ghost+lifting;dying-cost;subterms;affine;narrow-roots;two-valued-selects;bit-intrinsics;max-vars=16;min-ast-size=3;max-tree-nodes=48;timeout=5000

; 1. Masked borrow-propagation zero-test `or(zext((-(x & 3)) & 268), C)` -> `select((x & 3) == 0, C, C|268)`.
; CHECK-LABEL: @masked_neg_zero_test(
; CHECK-NOT: sub i32 0
; CHECK: and i{{32|64}} {{.*}}, 3
; CHECK: icmp eq i{{32|64}} {{.*}}, 0
; CHECK: select i1 {{.*}}, i64 5815210608, i64 5815210876
; CHECK: ret i64
define i64 @masked_neg_zero_test(i32 %x) {
entry:
  %0 = and i32 %x, 3
  %1 = sub i32 0, %0
  %2 = and i32 %1, 268
  %3 = zext i32 %2 to i64
  %4 = or i64 %3, 5815210608
  ret i64 %4
}

; 2. Masked decrement borrow-propagation test `((((x & 0xFFFFFFFF) ^ 1) - 1) >> 56) & 128` -> `select((x & 0xFFFFFFFF) == 1, 128, 0)`.
; CHECK-LABEL: @masked_dec_eq_test(
; CHECK-NOT: lshr i64
; CHECK: and i64 %x, 4294967295
; CHECK: icmp eq i64 {{.*}}, 1
; CHECK: select i1 {{.*}}, i64 128, i64 0
; CHECK: ret i64
define i64 @masked_dec_eq_test(i64 %x) {
entry:
  %0 = and i64 %x, 4294967295
  %1 = xor i64 %0, 1
  %2 = add i64 %1, -1
  %3 = lshr i64 %2, 56
  %4 = and i64 %3, 128
  ret i64 %4
}
