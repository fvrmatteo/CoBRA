; RUN: opt -load-pass-plugin=%cobra_pass -passes='cobra-simplify<verified;sweep;affine;two-valued-selects;dying-cost;families=semilinear+bitwise;timeout=5000>' -S %s | FileCheck %s
; COBRA_PARAMS: sweep;affine;two-valued-selects;dying-cost;families=semilinear+bitwise;timeout=5000

; Sign-bit equality: `((206402500 - zext(x)) & (zext(x) - 206402502)) >> 63 == zext(x == 206402501)`.
; CHECK-LABEL: @sign_bit_equality(
; CHECK-NEXT: entry:
; CHECK-NEXT: %[[CMP:.*]] = icmp eq i32 %x, 206402501
; CHECK-NEXT: %[[EXT:.*]] = zext i1 %[[CMP]] to i64
; CHECK-NEXT: ret i64 %[[EXT]]
define i64 @sign_bit_equality(i32 %x) {
entry:
  %0 = zext i32 %x to i64
  %1 = sub i64 206402500, %0
  %2 = add i64 %0, -206402502
  %3 = and i64 %1, %2
  %4 = lshr i64 %3, 63
  ret i64 %4
}

; Lowest-set-bit zero test: `((x & -x) - 1) >> 63 == zext(x == 0)`.
; CHECK-LABEL: @lsb_zero_test(
; CHECK-NEXT: entry:
; CHECK-NEXT: %[[CMP:.*]] = icmp eq i64 %x, 0
; CHECK-NEXT: %[[EXT:.*]] = zext i1 %[[CMP]] to i64
; CHECK-NEXT: ret i64 %[[EXT]]
define i64 @lsb_zero_test(i64 %x) {
entry:
  %0 = sub i64 0, %x
  %1 = and i64 %x, %0
  %2 = add i64 %1, -1
  %3 = lshr i64 %2, 63
  ret i64 %3
}

; Two-valued select equality via high-bit multiply/xor/shift.
; CHECK-LABEL: @two_valued_mul_eq_zero(
; CHECK-NEXT: entry:
; CHECK-NEXT: %[[CMP:.*]] = icmp eq i32 %x, 0
; CHECK-NEXT: %[[SEL:.*]] = select i1 %[[CMP]], i64 5815363692, i64 5815363236
; CHECK-NEXT: ret i64 %[[SEL]]
define i64 @two_valued_mul_eq_zero(i32 %x) {
entry:
  %0 = zext i32 %x to i64
  %1 = mul i64 %0, -4
  %2 = xor i64 %1, -3316038060006119497
  %3 = lshr i64 %2, 48
  %4 = and i64 %3, 456
  %5 = add i64 %4, 5815363236
  ret i64 %5
}
