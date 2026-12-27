; RUN: opt -load-pass-plugin=%cobra_pass -passes='cobra-simplify<verified>' -S %s | FileCheck %s
; COBRA_PARAMS: families=semilinear+bitwise+ghost+lifting+template;timeout=20000

; Reverse-topological SharedCut ordering: `%neg = sub 0, %x` is a shared node
; that depends on the shared node `%x`, while `%x` is discovered shallower in
; BFS via `%m1 = add %x, -1`. Holding `%x` opaque while expanding `%neg` exposes
; the 1-variable identity `((x-1)>>1 ^ 0x3FFFFFFF) - (((-x)>>1 | (-x)&0x80000000) ^ 0xC0000000)`
; == `(x - 1) & 0x80000000`, even when `%x` is computed by an irreducible hash.

; CHECK-LABEL: @shared_cut_topo_order(
; CHECK-NOT: xor i32 {{.*}}, 1073741823
; CHECK-NOT: xor i32 {{.*}}, -1073741824
; CHECK: and i32 {{.*}}, -2147483648
; CHECK: ret i32
define i32 @shared_cut_topo_order(i32 %a, i32 %b) {
  %h0 = xor i32 %a, %b
  %h1 = mul i32 %h0, 16777619
  %h2 = lshr i32 %h1, 13
  %x = xor i32 %h1, %h2
  %m1 = add i32 %x, -1
  %s1 = lshr i32 %m1, 1
  %x1 = xor i32 %s1, 1073741823
  %neg = sub i32 0, %x
  %s2 = lshr i32 %neg, 1
  %hi = and i32 %neg, -2147483648
  %o = or i32 %s2, %hi
  %x2 = xor i32 %o, -1073741824
  %r = sub i32 %x1, %x2
  ret i32 %r
}
