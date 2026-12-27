; RUN: opt -load-pass-plugin=%cobra_pass -passes='cobra-simplify<verified;affine;narrow-roots;two-valued-selects;dying-cost;timeout=5000>' -S %s | FileCheck %s
; COBRA_PARAMS: affine;narrow-roots;two-valued-selects;dying-cost;timeout=5000

declare i8 @llvm.ctpop.i8(i8)

; Positive 1: demanded low 32 bits of shifted-mask bitfield reassembly collapse
; to a single shift and mask `(%x >> 14) & 524287`.
; CHECK-LABEL: @demanded_shifted_slice_merge(
; CHECK-NOT: shl i64
; CHECK: lshr i64 %x, 14
; CHECK: and i64 {{.*}}, 524287
; CHECK: trunc i64 {{.*}} to i32
; CHECK: ret i32
define i32 @demanded_shifted_slice_merge(i64 %x) {
entry:
  %0 = lshr i64 %x, 32
  %1 = and i64 %0, 1
  %2 = and i64 %x, 1073725440
  %3 = or i64 %1, %2
  %4 = shl i64 %3, 18
  %5 = lshr i64 %x, 14
  %6 = and i64 %5, 196608
  %7 = or i64 %4, %6
  %8 = lshr i64 %2, 14
  %9 = or i64 %7, %8
  %r = trunc i64 %9 to i32
  ret i32 %r
}

; Positive 2: sparse non-contiguous demanded mask (`0xFFFFE00000003FFF`) prunes
; the middle masked term `(x & 0x3FFFC000)` that lies wholly outside demand.
; CHECK-LABEL: @sparse_demanded_mask_prunes_dead_or(
; CHECK-NOT: 1073725440
; CHECK: lshr i64 %x, 32
; CHECK: and i64 {{.*}}, 1
; CHECK: ret i64
define i64 @sparse_demanded_mask_prunes_dead_or(i64 %x) {
entry:
  %0 = lshr i64 %x, 32
  %1 = and i64 %0, 1
  %2 = and i64 %x, 1073725440
  %3 = or i64 %1, %2
  %r = and i64 %3, -35184372072449
  ret i64 %r
}

; Positive 3: full-width root extracting bit 6 of a reconstructed flags word
; prunes all dead sibling flag bits through the internal shift and mask.
; CHECK-LABEL: @internal_shift_mask_prunes_flags_or_chain(
; CHECK-NOT: llvm.ctpop
; CHECK-NOT: 2562
; CHECK: icmp eq i64 %a, 0
; CHECK: ret i8
define i8 @internal_shift_mask_prunes_flags_or_chain(i64 %a, i64 %b) {
entry:
  %0 = icmp eq i64 %a, 0
  %1 = select i1 %0, i64 64, i64 0
  %2 = icmp sgt i64 %b, 9223372036854775803
  %3 = select i1 %2, i64 2562, i64 514
  %4 = or i64 %1, %3
  %5 = xor i64 %a, %b
  %6 = and i64 %5, 16
  %7 = or i64 %4, %6
  %8 = lshr i64 %a, 56
  %9 = and i64 %8, 128
  %10 = or i64 %7, %9
  %11 = trunc i64 %a to i8
  %12 = call i8 @llvm.ctpop.i8(i8 %11)
  %13 = shl i8 %12, 2
  %14 = and i8 %13, 4
  %15 = icmp ugt i64 %b, -5
  %16 = zext i1 %15 to i8
  %17 = or i8 %14, %16
  %18 = xor i8 %17, 4
  %19 = zext i8 %18 to i64
  %20 = or i64 %10, %19
  %21 = trunc i64 %20 to i8
  %22 = lshr i8 %21, 6
  %23 = and i8 %22, 1
  ret i8 %23
}

; Negative: when the high bits shifted by `shl 18` ARE demanded (full i64 return),
; `(x & 0x3FFFC000) << 18` contributes live bits 32..47 and MUST NOT be dropped.
; CHECK-LABEL: @full_width_live_high_bits_kept(
; CHECK: 1073725440
; CHECK: {{mul i64 .*, 262144|shl i64 .*, 18}}
; CHECK: ret i64
define i64 @full_width_live_high_bits_kept(i64 %x) {
entry:
  %0 = lshr i64 %x, 32
  %1 = and i64 %0, 1
  %2 = and i64 %x, 1073725440
  %3 = or i64 %1, %2
  %4 = shl i64 %3, 18
  %5 = lshr i64 %x, 14
  %6 = and i64 %5, 196608
  %7 = or i64 %4, %6
  %8 = lshr i64 %2, 14
  %9 = or i64 %7, %8
  ret i64 %9
}
