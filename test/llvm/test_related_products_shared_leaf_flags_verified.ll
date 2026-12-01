; `products=shared-leaf` reads `x * -K` over the function's own `x * K`, which
; promised no signed overflow (`nsw`) where `x * -K` promised nothing. The zero
; test over the two products is rewritten over `x * K` alone; read there, the
; flag would make the test poison where it was not. The shared product drops
; its poison flags when a rewrite reads it in place of the products it stands for.
;
; RUN: opt -load-pass-plugin=%cobra_pass -passes='cobra-simplify<verified;COBRA_PARAMS>' -S %s | FileCheck %s
; COBRA_PARAMS: products=shared-leaf;families=semilinear+bitwise;timeout=10000
;
; CHECK-LABEL: @opposite(
; CHECK: %m = mul i64 %x, 1099511628211{{(, !cobra.mba ![0-9]+)?$}}
; CHECK-NOT: mul i64 %x, -1099511628211
; CHECK: ret i1
define i1 @opposite(i64 %x, ptr %out) {
  %m = mul nsw i64 %x, 1099511628211
  store i64 %m, ptr %out
  %low = add i64 %m, -358500389574113596
  %n = mul i64 %x, -1099511628211
  %high = add i64 %n, 358500389574113596
  %bit = and i64 %low, %high
  %less = add i64 %bit, -1
  %zero = icmp slt i64 %less, 0
  ret i1 %zero
}
