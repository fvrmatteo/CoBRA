; RUN: opt -load-pass-plugin=%cobra_pass -passes='cobra-simplify<verified;affine;narrow-roots;two-valued-selects;dying-cost;timeout=5000>' -S %s | FileCheck %s
; COBRA_PARAMS: affine;narrow-roots;two-valued-selects;dying-cost;timeout=5000

declare i64 @llvm.fshl.i64(i64, i64, i64)

; Positive 1: narrow unsigned carry-select inside a 64-bit affine MBA collapses
; even when `boolean_variables` is off (`zext(v) + 0x15BEC0000`).
; CHECK-LABEL: @narrow_unsigned_carry_select_affine(
; CHECK-NOT: icmp
; CHECK-NOT: select
; CHECK: zext i32 %v to i64
; CHECK: add i64 {{.*}}, 5837160448
; CHECK: ret i64
define i64 @narrow_unsigned_carry_select_affine(i32 %v) {
entry:
  %0 = zext i32 %v to i64
  %1 = add i64 %0, 3689676800
  %2 = and i64 %1, 4294967295
  %3 = icmp ult i32 %v, -1542193152
  %4 = select i1 %3, i32 376597595, i32 376597592
  %5 = zext i32 %4 to i64
  %6 = shl i64 %5, 32
  %7 = or i64 %2, %6
  %8 = xor i64 %7, 1617474352129769472
  ret i64 %8
}

; Positive 2: narrow signed sign-extension obfuscated via `select(icmp slt i32)`
; and `fshl(..., 32)` collapses without `boolean_variables` (and without being
; dropped by `min_ast_size` on the single-node `fshl` root).
; CHECK-LABEL: @narrow_signed_fshl_sext(
; CHECK-NOT: llvm.fshl
; CHECK-NOT: select
; CHECK: zext i32 %x to i64
; CHECK: xor i64 {{.*}}, 2147483648
; CHECK: add i64 {{.*}}, -2147483648
; CHECK: ret i64
define i64 @narrow_signed_fshl_sext(i32 %x) {
entry:
  %0 = zext i32 %x to i64
  %1 = shl nuw i64 %0, 32
  %2 = or disjoint i64 %1, 4294967295
  %3 = icmp slt i32 %x, 0
  %4 = select i1 %3, i64 %2, i64 %1
  %5 = call i64 @llvm.fshl.i64(i64 %4, i64 %4, i64 32)
  ret i64 %5
}

; Negative: when the select threshold does NOT match the 32-bit carry boundary,
; the result is genuinely piecewise and the select MUST remain.
; CHECK-LABEL: @narrow_select_non_identity_kept(
; CHECK: icmp ult i32 %v, -1542193100
; CHECK: select i1
; CHECK: ret i64
define i64 @narrow_select_non_identity_kept(i32 %v) {
entry:
  %0 = zext i32 %v to i64
  %1 = add i64 %0, 3689676800
  %2 = and i64 %1, 4294967295
  %3 = icmp ult i32 %v, -1542193100
  %4 = select i1 %3, i32 376597595, i32 376597592
  %5 = zext i32 %4 to i64
  %6 = shl i64 %5, 32
  %7 = or i64 %2, %6
  %8 = xor i64 %7, 1617474352129769472
  ret i64 %8
}
