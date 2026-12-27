; RUN: opt -load-pass-plugin=%cobra_pass -passes='cobra-simplify<verified;subterms;affine;narrow-roots;two-valued-selects;shared-values;products=shared-leaf>' -S %s | FileCheck %s
; COBRA_PARAMS: subterms;affine;narrow-roots;two-valued-selects;shared-values;products=shared-leaf;timeout=20000

; Positive 1: Three constant products whose multipliers agree modulo 2^K on all
; demanded bits (`0x9E3779B9`, `0x1E3779B9 << 3` on bits 0..33, `0x1E3779B9 << 19`
; on bits 0..47) unify under `products=shared-leaf` and collapse to 3 instructions.
; CHECK-LABEL: @split_hash_demanded_congruence(
; CHECK-NOT: 4055616968
; CHECK-NOT: 265788913614848
; CHECK: mul i64 %x, 2654435769
; CHECK: lshr i64 {{.*}}, 13
; CHECK: and i64 {{.*}}, 524287
; CHECK: ret i64
define i64 @split_hash_demanded_congruence(i64 %x) {
entry:
  %0 = mul i64 %x, 4055616968
  %1 = lshr i64 %0, 16
  %2 = and i64 %1, 196608
  %3 = mul i64 %x, 2654435769
  %4 = lshr i64 %3, 13
  %5 = and i64 %4, 262144
  %6 = or i64 %2, %5
  %7 = mul i64 %x, 265788913614848
  %8 = lshr i64 %7, 32
  %9 = and i64 %8, 65535
  %10 = or i64 %6, %9
  ret i64 %10
}

; Positive 2: `mul i16 (trunc i32 %x), 31161` unifies with `mul i64 (sext i32 %x), -1640531527`.
; CHECK-LABEL: @sext_and_trunc_shared_product(
; CHECK-NOT: mul i16
; CHECK: mul i64
; CHECK: lshr i64 {{.*}}, 5
; CHECK: ret i64
define i64 @sext_and_trunc_shared_product(i32 %x) {
entry:
  %0 = sext i32 %x to i64
  %1 = mul i64 %0, -1640531527
  %2 = xor i64 %1, 4321605039284771879
  %3 = and i64 %2, 4294901760
  %4 = trunc i32 %x to i16
  %5 = mul i16 %4, 31161
  %6 = xor i16 %5, 23591
  %7 = zext i16 %6 to i64
  %8 = or i64 %3, %7
  %9 = lshr i64 %8, 5
  %10 = xor i64 %9, 3166453160673
  ret i64 %10
}

; Negative: When bit 34 of `x * 4055616968` IS demanded (mask 0x70000 >> 16),
; `0x1E3779B9 << 3` disagrees with `0x9E3779B9 << 3` at bit 34 and MUST NOT unify.
; CHECK-LABEL: @non_congruent_demanded_bit_preserved(
; CHECK: mul i64 %x, 4055616968
; CHECK: mul i64 %x, 2654435769
; CHECK: ret i64
define i64 @non_congruent_demanded_bit_preserved(i64 %x) {
entry:
  %0 = mul i64 %x, 4055616968
  %1 = lshr i64 %0, 16
  %2 = and i64 %1, 458752
  %3 = mul i64 %x, 2654435769
  %4 = lshr i64 %3, 13
  %5 = and i64 %4, 524288
  %6 = or i64 %2, %5
  ret i64 %6
}
