; RUN: opt -load-pass-plugin=%cobra_pass -passes='cobra-simplify<verified;sweep;boolean;affine;narrow-roots;products=shared-leaf;dying-cost;families=semilinear+bitwise;timeout=5000>' -S %s | FileCheck %s
; COBRA_PARAMS: sweep;boolean;affine;narrow-roots;products=shared-leaf;dying-cost;families=semilinear+bitwise;timeout=5000

; Narrow-product leaf unification: `mul i32 (trunc %x), C` and `mul i64 %x, 2*C`
; unify onto `mul i64 %x, C`, collapsing 21-instruction shift-carry MBA to
; `((%x * 1431655765) >> 13) & 524287`.
; CHECK-LABEL: @narrow_product_unification(
; CHECK: %[[M:.*]] = mul i64 %x, 1431655765
; CHECK-NOT: mul i32
; CHECK-NOT: mul i64 %x, 2863311530
; CHECK: %[[A:.*]] = and i64 %[[M]], 4294959104
; CHECK: lshr i64 %[[A]], 13
; CHECK: and i64 {{.*}}, 524287
; CHECK: ret i64
define i64 @narrow_product_unification(i64 %x) {
  %m64 = mul i64 %x, 1431655765
  %tx = trunc i64 %x to i32
  %m32 = mul i32 %tx, 1431655765
  %m2 = mul i64 %x, 2863311530
  %a0 = add i64 %m2, 8589918208
  %c0 = icmp ugt i32 %m32, 8191
  %s0 = select i1 %c0, i64 2, i64 0
  %r0 = lshr i64 %a0, 32
  %b0 = and i64 %r0, 1
  %o0 = or i64 %s0, %b0
  %a1 = add i64 %m2, 4294950912
  %r1 = lshr i64 %m2, 2
  %b1 = and i64 %r1, 2147483647
  %sh = shl i64 %o0, 30
  %r2 = lshr i64 %a1, 2
  %b2 = and i64 %r2, 1073741823
  %x1 = xor i64 %b1, 4095
  %a2 = add i64 %x1, 2147483649
  %a3 = add i64 %a2, %b2
  %a4 = add i64 %a3, %sh
  %r3 = lshr i64 %a4, 13
  %res = and i64 %r3, 524287
  %out = xor i64 %res, %m64
  ret i64 %out
}
