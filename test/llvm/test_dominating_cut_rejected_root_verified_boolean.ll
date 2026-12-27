; RUN: opt -load-pass-plugin=%cobra_pass -passes='cobra-simplify<verified;boolean>' -S %s | FileCheck %s
; COBRA_PARAMS: families=semilinear+bitwise+ghost+lifting;timeout=20000

; Dominating-node articulation cut on a rejected full root: `%d` dominates all
; paths from `%r` to its leaves across an irreducible hash below `%d`. Cutting
; at `%d` isolates the 1-variable identity over `%d` and its comparison `%is0`,
; collapsing the whole subtraction to `zext i1 (%d == 0)`.

; CHECK-LABEL: @dominating_cut_select_sub(
; CHECK-NOT: sub i32
; CHECK: icmp eq i32 {{.*}}, 0
; CHECK: zext i1 {{.*}} to i32
; CHECK: ret i32
define i32 @dominating_cut_select_sub(i64 %k) {
  %m0 = xor i64 %k, -2990745181865498969
  %m1 = mul i64 %m0, 1099511628211
  %t0 = trunc i64 %m1 to i32
  %s0 = lshr i32 %t0, 16
  %x0 = xor i32 %s0, 19762
  %lo = and i32 %t0, 65535
  %o0 = or i32 %x0, %lo
  %s1 = lshr i64 %m1, 32
  %t1 = trunc i64 %s1 to i32
  %d = or i32 %o0, %t1
  %sh = shl i32 %d, 2
  %m4 = add i32 %sh, -4
  %h1 = lshr i32 %m4, 1
  %lhs = or i32 %h1, 1
  %is0 = icmp eq i32 %d, 0
  %sel = select i1 %is0, i32 0, i32 2
  %o1 = or i32 %m4, %sel
  %rhs = lshr i32 %o1, 1
  %r = sub i32 %lhs, %rhs
  ret i32 %r
}
