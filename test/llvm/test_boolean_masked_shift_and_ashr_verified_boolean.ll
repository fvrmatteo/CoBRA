; RUN: opt -load-pass-plugin=%cobra_pass -passes='cobra-simplify<verified;boolean;two-valued-selects>' -S %s | FileCheck %s
; COBRA_PARAMS: two-valued-selects;narrow-roots;families=semilinear+bitwise+ghost+lifting;timeout=20000

; Generic `boolean_reading` condition normalization + cheapest representative:
; 1. `(lshr x, 31) | -2` depends only on bit 0 of `lshr x, 31` (`(x >> 31) & 1`),
;    which equals `icmp eq i32 %v, -1`. Choosing the cheaper `icmp` representative
;    collapses the whole tree to a single `select`.
; 2. `(ashr x, 30) & -2` annihilates bit 0 of the shift and equals `-(x >> 31) & -2`,
;    which merges with `icmp eq i64 %x, 0` and collapses to `sext i1`.

; CHECK-LABEL: @masked_lshr_or_neg2(
; CHECK-NOT: lshr i64
; CHECK: %cmp = icmp eq i32 %v, -1
; CHECK: select i1 %cmp, i64 5815716868, i64 5815723770
; CHECK: ret i64
define i64 @masked_lshr_or_neg2(i32 %v) {
  %p1 = add i32 %v, 1
  %hi = lshr i32 %p1, 16
  %lo = and i32 %p1, 65535
  %o = or i32 %hi, %lo
  %z = zext i32 %o to i64
  %a = add i64 %z, 4294967295
  %sh = lshr i64 %a, 31
  %or2 = or i64 %sh, -2
  %p = add i64 %or2, 1
  %m = and i64 %p, -9223372036854764802
  %cmp = icmp eq i32 %v, -1
  %sel = select i1 %cmp, i64 2052, i64 -9223372036854773756
  %x = xor i64 %m, %sel
  %r = or i64 %x, 5815714816
  ret i64 %r
}

; CHECK-LABEL: @masked_ashr_30_and_neg2(
; CHECK-NOT: ashr i32
; CHECK: %cmp = icmp eq i64 %x, 0
; CHECK: select i1 %cmp, i64 4294967295, i64 0
; CHECK: trunc i64 {{.*}} to i32
; CHECK: ret i32
define i32 @masked_ashr_30_and_neg2(i64 %x) {
  %neg = sub i64 0, %x
  %t0 = trunc i64 %neg to i32
  %s0 = lshr i32 %t0, 16
  %xk = xor i64 %neg, -2990745181865498969
  %s1 = lshr i64 %xk, 32
  %t1 = trunc i64 %s1 to i32
  %x1 = xor i32 %t1, 48410
  %o1 = or i32 %s0, %x1
  %o2 = or i32 %o1, %t0
  %m = and i32 %o2, 65535
  %s2 = lshr i64 %xk, 48
  %t2 = trunc i64 %s2 to i32
  %x2 = xor i32 %t2, 54910
  %o3 = or i32 %m, %x2
  %sub = add i32 %o3, -1
  %ash = ashr i32 %sub, 30
  %hi = and i32 %ash, -2
  %cmp = icmp eq i64 %x, 0
  %lo = zext i1 %cmp to i32
  %r = or i32 %hi, %lo
  ret i32 %r
}
