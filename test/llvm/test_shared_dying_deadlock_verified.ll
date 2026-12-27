; RUN: opt -load-pass-plugin=%cobra_pass -passes='cobra-simplify<verified;families=semilinear+bitwise+ghost+lifting;dying-cost;subterms;affine;narrow-roots;two-valued-selects;bit-intrinsics;wide-roots;wide-roots-shared;wide-roots-dominating;propagate-constants;boolean;conditions;max-vars=16;min-ast-size=3;max-tree-nodes=48;max-shared-cuts=4;timeout=5000>,dce' -S %s | FileCheck %s
; COBRA_PARAMS: families=semilinear+bitwise+ghost+lifting;dying-cost;subterms;affine;narrow-roots;two-valued-selects;bit-intrinsics;wide-roots;wide-roots-shared;wide-roots-dominating;propagate-constants;boolean;conditions;max-vars=16;min-ast-size=3;max-tree-nodes=48;max-shared-cuts=4;timeout=5000

; 1. Positive test: two sibling roots (%r1, %r2) share a 10-inst RCR-1 MBA cone.
;    Under `dying-cost`, rewriting either root alone adds net instructions, but
;    the multi-root deadlock breaker commits both jointly for a strict net shrink.
; CHECK-LABEL: @shared_cone_dying_deadlock(
; CHECK-NOT: icmp ult
; CHECK-NOT: select i1
; CHECK-NOT: lshr i64
; CHECK: add i64 {{.*}}, -1357997548
; CHECK: xor i64 {{.*}}, -5277507900453742765
; CHECK: ret void
define void @shared_cone_dying_deadlock(i64 noundef %a, i64 noundef %b, ptr %out1, ptr %out2) {
entry:
  %0 = and i64 %b, 1023
  %1 = shl i64 %a, 10
  %2 = or i64 %1, %0
  %3 = lshr i64 %2, 1
  %4 = and i64 %0, 1
  %5 = add i64 %2, %4
  %6 = icmp ult i64 %5, %2
  %7 = lshr i64 %5, 1
  %8 = select i1 %6, i64 -9223372036854775808, i64 0
  %9 = add i64 %3, -1357997548
  %10 = add i64 %9, %7
  %r1 = add i64 %10, %8
  %11 = xor i64 %10, -5277507900453742765
  %r2 = add i64 %8, %11
  store i64 %r1, ptr %out1, align 8
  store i64 %r2, ptr %out2, align 8
  ret void
}

; 2. Negative test: when a shared word is externally pinned by a store,
;    a single-bit extraction off that word must NOT bloat into multiple ops.
; CHECK-LABEL: @pinned_shared_no_bloat(
; CHECK: store i64 %mid, ptr %pin
; CHECK: lshr i64 %mid, 31
; CHECK: ret i64
define i64 @pinned_shared_no_bloat(i64 noundef %x, i64 noundef %y, ptr %pin) {
entry:
  %0 = mul i64 %x, 1099511628211
  %1 = lshr i64 %0, 32
  %2 = xor i64 %0, %1
  %3 = xor i64 %2, %y
  %mid = and i64 %3, 3221221713
  store i64 %mid, ptr %pin, align 8
  %bit = lshr i64 %mid, 31
  ret i64 %bit
}
