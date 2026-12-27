; RUN: opt -load-pass-plugin=%cobra_pass -passes='cobra-simplify<verified;subterms;affine;narrow-roots;two-valued-selects;shared-values;products=shared-leaf>' -S %s | FileCheck %s
; COBRA_PARAMS: subterms;affine;narrow-roots;two-valued-selects;shared-values;products=shared-leaf;timeout=20000

; Positive 1: Exact unsigned upper-bound propagation on `kAdd` proves bit 32 is
; zero in `(((x & 0xFFFFFFFF) + 2 + (x & 1)) >> 1)`, shrinking `& 0x100000001` to `& 1`.
; CHECK-LABEL: @carry_upper_bound_drops_bit32(
; CHECK-NOT: 4294967297
; CHECK: and i64 {{.*}}, 1
; CHECK: ret i64
define i64 @carry_upper_bound_drops_bit32(i64 %x) {
entry:
  %0 = and i64 %x, 4294967295
  %1 = add i64 %0, 2
  %2 = and i64 %x, 1
  %3 = add i64 %1, %2
  %4 = lshr i64 %3, 1
  %5 = and i64 %4, 4294967297
  ret i64 %5
}

; Negative: With 33-bit mask `0x1FFFFFFFF`, bit 32 CAN be set after `>> 1`, so
; `& 4294967297` MUST NOT drop bit 32.
; CHECK-LABEL: @carry_upper_bound_keeps_live_bit32(
; CHECK: 4294967297
; CHECK: ret i64
define i64 @carry_upper_bound_keeps_live_bit32(i64 %x) {
entry:
  %0 = and i64 %x, 8589934591
  %1 = add i64 %0, 2
  %2 = and i64 %x, 1
  %3 = add i64 %1, %2
  %4 = lshr i64 %3, 1
  %5 = and i64 %4, 4294967297
  ret i64 %5
}

; Positive 2: `((x << 1) & 0x0FFFFFFE) >> 20 | ((x >> 19) & 0xF00)` collapses to
; `(x >> 19) & 4095`.
; CHECK-LABEL: @shl_then_shr_slice_merge(
; CHECK-NOT: shl i64
; CHECK-NOT: or i64
; CHECK: lshr i64 %x, 19
; CHECK: and i64 {{.*}}, 4095
; CHECK: ret i64
define i64 @shl_then_shr_slice_merge(i64 %x) {
entry:
  %0 = shl i64 %x, 1
  %1 = and i64 %0, 268435454
  %2 = lshr i64 %1, 20
  %3 = lshr i64 %x, 19
  %4 = and i64 %3, 3840
  %5 = or i64 %2, %4
  ret i64 %5
}

; Positive 3: `(((x ^ K) >> 32) & 0xFFFF) ^ ((K >> 32) & 0xFFFF)` cancels the XOR key.
; CHECK-LABEL: @xor_shr_and_xor_cancel(
; CHECK-NOT: xor i64
; CHECK: lshr i64 %x, 32
; CHECK: and i64 {{.*}}, 65535
; CHECK: ret i64
define i64 @xor_shr_and_xor_cancel(i64 %x) {
entry:
  %0 = xor i64 %x, -3316038060006119497
  %1 = lshr i64 %0, 32
  %2 = and i64 %1, 65535
  %3 = xor i64 %2, 4340
  ret i64 %3
}

; Positive 4: 0/1 `icmp eq` algebraic collapse + negated dominating `icmp` reuse
; collapses the select-xor-neg chain to a single `select i1 %cmp, i64 0, i64 -1`.
; CHECK-LABEL: @zero_one_icmp_and_negated_reuse(
; CHECK-NOT: sub i64 0
; CHECK: %bit = and i64 %x, 1073741824
; CHECK: %cmp = icmp eq i64 %bit, 0
; CHECK: select i1 %cmp, i64 0, i64 -1
; CHECK: ret i64
define i64 @zero_one_icmp_and_negated_reuse(i64 %x, i64 %y) {
entry:
  %bit = and i64 %x, 1073741824
  %cmp = icmp eq i64 %bit, 0
  %m = and i64 %y, 4294967295
  %a1 = add i64 %m, 2
  %b0 = and i64 %y, 1
  %a2 = add i64 %a1, %b0
  %s1 = lshr i64 %a2, 1
  %z01 = and i64 %s1, 4294967297
  %is0 = icmp eq i64 %z01, 0
  %inv = zext i1 %is0 to i64
  %sel = select i1 %cmp, i64 %z01, i64 %inv
  %xr = xor i64 %sel, %z01
  %neg = sub i64 0, %xr
  ret i64 %neg
}
