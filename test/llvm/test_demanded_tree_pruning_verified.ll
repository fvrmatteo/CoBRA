; RUN: opt -load-pass-plugin=%cobra_pass -passes='cobra-simplify<verified;subterms;affine;narrow-roots;two-valued-selects;shared-values;products=shared-leaf>' -S %s | FileCheck %s
; COBRA_PARAMS: subterms;affine;narrow-roots;two-valued-selects;shared-values;products=shared-leaf;timeout=20000

declare i8 @llvm.ctpop.i8(i8)
declare i64 @llvm.fshl.i64(i64, i64, i64)

; Positive 1: Top-down demanded-bit pruning during tree collection eliminates
; dead ctpop/select/bit-lane branches so bit-6 extraction collapses to zext i1.
; CHECK-LABEL: @pruned_eflags_bit6(
; CHECK-NOT: llvm.ctpop
; CHECK-NOT: select i1
; CHECK: icmp eq i64 %x, -72
; CHECK: zext i1 {{.*}} to i8
; CHECK: ret i8
define i8 @pruned_eflags_bit6(i64 %x) {
entry:
  %0 = add i64 %x, 72
  %1 = icmp eq i64 %0, 0
  %2 = select i1 %1, i32 578, i32 514
  %3 = add i64 %x, 64
  %4 = icmp slt i64 %0, %3
  %5 = select i1 %4, i32 2048, i32 0
  %6 = or i32 %2, %5
  %7 = xor i64 %0, %x
  %8 = and i64 %7, 16
  %9 = lshr i64 %0, 56
  %10 = and i64 %9, 128
  %11 = or i64 %8, %10
  %12 = trunc i64 %11 to i32
  %13 = or i32 %6, %12
  %14 = trunc i64 %0 to i8
  %15 = call range(i8 0, 9) i8 @llvm.ctpop.i8(i8 %14)
  %16 = shl i8 %15, 2
  %17 = and i8 %16, 4
  %18 = icmp ult i64 %0, %3
  %19 = zext i1 %18 to i8
  %20 = or i8 %17, %19
  %21 = xor i8 %20, 4
  %22 = zext i8 %21 to i32
  %23 = or i32 %13, %22
  %24 = trunc i32 %23 to i8
  %25 = lshr i8 %24, 6
  %26 = and i8 %25, 1
  ret i8 %26
}

; Positive 2: Constant-arm inverted i1 select on narrow root emits a single
; narrow `select i1 %0, i8 0, i8 1` (1 inst) instead of wide select + trunc.
; CHECK-LABEL: @inverted_constant_select_i8(
; CHECK-NOT: trunc i64
; CHECK-NOT: lshr i8
; CHECK: %0 = icmp ugt i32 %v, 1440810639
; CHECK: select i1 %0, i8 0, i8 1
; CHECK: ret i8
define i8 @inverted_constant_select_i8(i32 %v) {
entry:
  %0 = icmp ugt i32 %v, 1440810639
  %1 = select i1 %0, i64 514, i64 582
  %2 = trunc i64 %1 to i8
  %3 = lshr i8 %2, 2
  %4 = and i8 %3, 1
  ret i8 %4
}

; Positive 3: Dead bit-lanes under funnel shift collapse all 0-demanded cones to 0.
; CHECK-LABEL: @dead_fshl_low16(
; CHECK-NOT: llvm.fshl
; CHECK: ret i16 0
define i16 @dead_fshl_low16(i1 %flag, i64 %a, i16 %b) {
entry:
  %0 = select i1 %flag, i64 17, i64 1
  %1 = lshr i64 %a, 63
  %2 = xor i64 %0, %1
  %3 = trunc i64 %2 to i16
  %4 = shl i16 %3, 5
  %5 = and i64 %a, 2196
  %6 = trunc i64 %5 to i16
  %7 = lshr i16 %6, 4
  %8 = or i16 %7, 29678
  %9 = shl i16 %8, 2
  %10 = xor i16 %4, %9
  %11 = and i16 %b, 1
  %12 = or i16 %10, %11
  %13 = shl i16 %12, 2
  %14 = xor i16 %13, 15394
  %15 = zext i16 %14 to i64
  %16 = call i64 @llvm.fshl.i64(i64 2, i64 %15, i64 50)
  %17 = trunc i64 %16 to i16
  ret i16 %17
}

; Negative: When bit 2 (which depends on ctpop) IS demanded, ctpop must stay live.
; CHECK-LABEL: @live_ctpop_bit2_preserved(
; CHECK: call range(i8 0, 9) i8 @llvm.ctpop.i8
; CHECK: ret i8
define i8 @live_ctpop_bit2_preserved(i64 %x) {
entry:
  %0 = add i64 %x, 72
  %1 = icmp eq i64 %0, 0
  %2 = select i1 %1, i32 578, i32 514
  %3 = trunc i64 %0 to i8
  %4 = call range(i8 0, 9) i8 @llvm.ctpop.i8(i8 %3)
  %5 = shl i8 %4, 2
  %6 = and i8 %5, 4
  %7 = xor i8 %6, 4
  %8 = zext i8 %7 to i32
  %9 = or i32 %2, %8
  %10 = trunc i32 %9 to i8
  %11 = lshr i8 %10, 2
  %12 = and i8 %11, 1
  ret i8 %12
}
