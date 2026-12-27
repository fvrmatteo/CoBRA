; RUN: opt -load-pass-plugin=%cobra_pass -passes='cobra-simplify<verified;sweep;boolean;subterms;affine;narrow-roots;two-valued-selects;propagate-constants;shared-values;dying-cost;families=semilinear+bitwise;timeout=5000>' -S %s | FileCheck %s
; COBRA_PARAMS: sweep;subterms;affine;narrow-roots;two-valued-selects;propagate-constants;shared-values;dying-cost;families=semilinear+bitwise;timeout=5000

declare i8 @llvm.ctpop.i8(i8)

; Demanded-bit pruning eliminates the irrelevant sign-flag shift (`lshr 56` /
; `and 128`) and `ctpop` subtrees and collapses the bit-6 extract from the
; constant-arm `select` directly to `zext i1 %1 to i8`.
; CHECK-LABEL: @masked_shift_eflags_extract(
; CHECK-NOT: lshr i64 {{.*}}, 56
; CHECK-NOT: and i64 {{.*}}, 128
; CHECK-NOT: llvm.ctpop
; CHECK-NOT: select i1
; CHECK: %1 = icmp eq i32 %0, 4980804
; CHECK: zext i1 %1 to i8
; CHECK: ret i8
define i8 @masked_shift_eflags_extract(i32 %v) {
entry:
  %0 = and i32 %v, -2097185
  %1 = icmp eq i32 %0, 4980804
  %2 = select i1 %1, i64 578, i64 514
  %3 = zext i32 %0 to i64
  %4 = add i64 %3, -4980804
  %5 = lshr i64 %4, 56
  %6 = and i64 %5, 128
  %7 = or i64 %2, %6
  %8 = trunc i64 %4 to i8
  %9 = call range(i8 0, 9) i8 @llvm.ctpop.i8(i8 %8)
  %10 = shl i8 %9, 2
  %11 = and i8 %10, 4
  %12 = xor i8 %11, 4
  %13 = zext i8 %12 to i64
  %14 = or i64 %7, %13
  %15 = trunc i64 %14 to i8
  %16 = lshr i8 %15, 6
  %17 = and i8 %16, 1
  ret i8 %17
}
