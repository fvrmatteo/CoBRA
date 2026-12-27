; RUN: opt -load-pass-plugin=%cobra_pass -passes='cobra-simplify<verified;families=semilinear+bitwise+ghost+lifting;dying-cost;subterms;narrow-roots;two-valued-selects;bit-intrinsics;max-vars=16;min-ast-size=3;max-tree-nodes=48;timeout=5000>,dce' -S %s | FileCheck %s
; COBRA_PARAMS: families=semilinear+bitwise+ghost+lifting;dying-cost;subterms;narrow-roots;two-valued-selects;bit-intrinsics;max-vars=16;min-ast-size=3;max-tree-nodes=48;timeout=5000

; 1. RCR-1 overflow-carry half-adder cancellation (without affine or boolean):
;    ((x >> 1) + C) + ((x + (x & 1)) >> 1) + (ult(x + (x & 1), x) ? 2^63 : 0) == x + C.
; CHECK-LABEL: @rcr1_add_carry_half_adder(
; CHECK-NOT: icmp ult
; CHECK-NOT: select
; CHECK-NOT: lshr
; CHECK: add i64 {{.*}}, -1357997548
; CHECK: ret i64
define i64 @rcr1_add_carry_half_adder(i64 %a, i64 %b) {
entry:
  %0 = and i64 %b, 1023
  %1 = shl i64 %a, 10
  %2 = or i64 %1, %0
  %3 = lshr i64 %2, 1
  %4 = add i64 %3, -1357997548
  %5 = and i64 %0, 1
  %6 = add i64 %2, %5
  %7 = lshr i64 %6, 1
  %8 = add i64 %4, %7
  %9 = icmp ult i64 %6, %2
  %10 = select i1 %9, i64 -9223372036854775808, i64 0
  %11 = add i64 %8, %10
  ret i64 %11
}

; 2. RCR-1 borrow-shift half-subtractor cancellation (without boolean):
;    ((x ^ y) >> 1 | 2^63) + ((x - ~y) >> 1 | (ult(x, ~y) ? 2^63 : 0)) - 1 == (x | y) - 1.
; CHECK-LABEL: @rcr1_sub_borrow_half_subtractor(
; CHECK-NOT: icmp ult
; CHECK-NOT: select
; CHECK-NOT: lshr
; CHECK: or i64
; CHECK: add i64 {{.*}}, -1
; CHECK: ret i64
define i64 @rcr1_sub_borrow_half_subtractor(i64 %x, i64 %y) {
entry:
  %0 = xor i64 %x, %y
  %1 = lshr i64 %0, 1
  %2 = or i64 %1, -9223372036854775808
  %3 = xor i64 %y, -1
  %4 = sub i64 %x, %3
  %5 = lshr i64 %4, 1
  %6 = icmp ult i64 %x, %3
  %7 = select i1 %6, i64 -9223372036854775808, i64 0
  %8 = or i64 %5, %7
  %9 = add i64 %2, %8
  %10 = add i64 %9, -1
  ret i64 %10
}

; 3. Demanded-mask half-adder under bitwise `&` and `<< 5`:
;    eliminates both `lshr(add, 1)` and dead `(c ^ d) >> 32`.
; CHECK-LABEL: @demanded_half_adder_under_mask(
; CHECK-NOT: lshr
; CHECK: xor i64 %a, %b
; CHECK: ret i64
define i64 @demanded_half_adder_under_mask(i64 %a, i64 %b, i64 %c, i64 %d) {
entry:
  %0 = or i64 %a, %b
  %1 = and i64 %0, 4294967295
  %2 = and i64 %b, 4294967295
  %3 = add i64 %a, %2
  %4 = lshr i64 %3, 1
  %5 = xor i64 %a, %2
  %6 = lshr i64 %5, 1
  %7 = sub i64 %4, %6
  %8 = and i64 %7, 4294967295
  %9 = sub i64 %1, %8
  %10 = xor i64 %c, %d
  %11 = lshr i64 %10, 32
  %12 = xor i64 %11, 10
  %13 = sub i64 %9, %12
  %14 = and i64 %13, 4294967295
  %15 = add i64 %12, 4294967293
  %16 = and i64 %15, 4294967295
  %17 = add i64 %14, %16
  %18 = shl i64 %17, 5
  %19 = and i64 %18, 224
  ret i64 %19
}

; 4. Carry-rounding shift merge: `(((x & 7) + 7) >> 3) + (x >> 3)` under 28-bit demand -> `(x + 7) >> 3`.
; CHECK-LABEL: @carry_rounding_merge(
; CHECK-NOT: and i64 %x, 7
; CHECK: add i64 %x, 7
; CHECK: lshr i64 {{.*}}, 3
; CHECK: ret i64
define i64 @carry_rounding_merge(i64 %x) {
entry:
  %0 = and i64 %x, 7
  %1 = add i64 %0, 7
  %2 = lshr i64 %1, 3
  %3 = lshr i64 %x, 3
  %4 = add i64 %2, %3
  %5 = and i64 %4, 268435455
  ret i64 %5
}
