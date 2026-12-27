; RUN: opt -load-pass-plugin=%cobra_pass -passes='cobra-simplify<verified;boolean;affine;narrow-roots;two-valued-selects;dying-cost;families=semilinear+bitwise;timeout=5000>' -S %s | FileCheck %s
; COBRA_PARAMS: affine;narrow-roots;two-valued-selects;dying-cost;families=semilinear+bitwise;timeout=5000

; Generalized `Select` condition & arm acceptance (`zext`/`xor`/`trunc i1` + `select` -> 0).
; CHECK-LABEL: @select_xor_zero(
; CHECK: ret i64 0
define i64 @select_xor_zero(i32 %a, i32 %b) {
entry:
  %0 = and i32 %a, 65535
  %1 = and i32 %b, 65535
  %2 = icmp ult i32 %0, %1
  %3 = zext i1 %2 to i64
  %4 = xor i64 %3, 1
  %5 = trunc i64 %4 to i1
  %6 = select i1 %5, i64 0, i64 -1
  %7 = select i1 %2, i64 0, i64 -1
  %8 = and i64 %6, %7
  ret i64 %8
}

; Nonlinear carry-select XOR MBA over 16-bit difference (`(%a - %b + 1) ^ 22400`).
; CHECK-LABEL: @carry_select_xor(
; CHECK-NOT: select i1
; CHECK-NOT: lshr i32
; CHECK: xor i32 {{.*}}, 22400
; CHECK: ret i32
define i32 @carry_select_xor(i32 %a, i32 %b) {
entry:
  %0 = sub i32 %a, %b
  %1 = add i32 %0, 1
  %2 = and i32 %1, 65535
  %3 = lshr i32 %2, 1
  %4 = xor i32 %3, 11200
  %5 = and i32 %2, -22401
  %6 = add i32 %2, -22400
  %7 = icmp uge i32 %2, 22400
  %8 = select i1 %7, i32 -2147483648, i32 0
  %9 = lshr i32 %6, 1
  %10 = sub i32 %5, %9
  %11 = add i32 %10, %4
  %12 = add i32 %11, %8
  %13 = and i32 %12, 65535
  ret i32 %13
}

; Overflow-carry select AND MBA: `(((a + b) >> 1) | select(a + b <u b, 2^63, 0)) - ((a ^ b) >> 1) == a & b`.
; CHECK-LABEL: @carry_select_and(
; CHECK-NOT: select i1
; CHECK-NOT: lshr i64
; CHECK: and i64 %a, %b
; CHECK: ret i64
define i64 @carry_select_and(i64 %a, i64 %b) {
entry:
  %0 = add i64 %a, %b
  %1 = lshr i64 %0, 1
  %2 = icmp ult i64 %0, %b
  %3 = select i1 %2, i64 -9223372036854775808, i64 0
  %4 = or i64 %1, %3
  %5 = xor i64 %a, %b
  %6 = lshr i64 %5, 1
  %7 = sub i64 %4, %6
  ret i64 %7
}
