; RUN: opt -load-pass-plugin=%cobra_pass -passes='cobra-simplify<verified>' -S %s | FileCheck %s
; COBRA_PARAMS: families=semilinear+bitwise+ghost+lifting;timeout=20000

; Full-adder identity with constant key: `(y ^ K) + ((y << 1) & (K << 1)) == y + K`.
; CoBRA's generic semilinear/bitwise synthesis handles this directly with zero ad-hoc rules.

; CHECK-LABEL: @adder_carry_const_key(
; CHECK-NOT: xor
; CHECK-NOT: and
; CHECK-NOT: shl
; CHECK: add i64 %y, 5815723098
; CHECK: ret i64
define i64 @adder_carry_const_key(i64 %y) {
  %x = xor i64 %y, 5815723098
  %s = shl i64 %y, 1
  %c = and i64 %s, 11631446196
  %r = add i64 %x, %c
  ret i64 %r
}
