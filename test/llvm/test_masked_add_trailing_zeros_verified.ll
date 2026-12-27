; RUN: opt -load-pass-plugin=%cobra_pass -passes='cobra-simplify<verified;affine;dying-cost;families=semilinear+bitwise;timeout=5000>' -S %s | FileCheck %s
; COBRA_PARAMS: affine;dying-cost;families=semilinear+bitwise;timeout=5000

; Masked-add with trailing zeros (`((x + 7) & 0x7FFFFFF0)`).
; CHECK-LABEL: @masked_add_trailing_zeros(
; CHECK-NEXT: entry:
; CHECK-NEXT: %[[ADD:.*]] = add i64 %x, 7
; CHECK-NEXT: %[[AND:.*]] = and i64 %[[ADD]], 2147483632
; CHECK-NEXT: ret i64 %[[AND]]
define i64 @masked_add_trailing_zeros(i64 %x) {
entry:
  %0 = and i64 %x, 7
  %1 = add i64 %0, 7
  %2 = lshr i64 %1, 3
  %3 = lshr i64 %x, 3
  %4 = add i64 %2, %3
  %5 = and i64 %4, 268435455
  %6 = shl i64 %5, 3
  %7 = and i64 %6, 2147483632
  ret i64 %7
}
