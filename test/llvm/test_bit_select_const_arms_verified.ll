; RUN: opt -load-pass-plugin=%cobra_pass -passes='cobra-simplify<verified;timeout=20000>' -S %s | FileCheck %s
; COBRA_PARAMS: timeout=20000

; A bit-test select between two integer constants (`select (trunc x to i1), C1, C2`)
; is lowered as `C2 ^ ((C1 ^ C2) & -(x & 1))`, preserving algebraic correlation with `x`.
; CHECK-LABEL: @bit_select_const_arms(
; CHECK-NEXT: ret i64 857254976
define i64 @bit_select_const_arms(i64 %x) {
  %bit = trunc i64 %x to i1
  %s = select i1 %bit, i64 100, i64 200
  %low = and i64 %x, 1
  %mul = mul i64 %low, 100
  %sum = add i64 %s, %mul
  %res = add i64 %sum, 857254776
  ret i64 %res
}

; Same with negated bit condition `xor (trunc x to i1), true`.
; CHECK-LABEL: @bit_select_const_arms_negated(
; CHECK-NEXT: ret i64 42
define i64 @bit_select_const_arms_negated(i64 %x) {
  %b0 = trunc i64 %x to i1
  %b1 = xor i1 %b0, true
  %s = select i1 %b1, i64 30, i64 10
  %low = and i64 %x, 1
  %mul = mul i64 %low, 20
  %sum = add i64 %s, %mul
  %res = add i64 %sum, 12
  ret i64 %res
}
