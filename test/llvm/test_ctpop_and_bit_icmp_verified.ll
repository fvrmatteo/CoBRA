; RUN: opt -load-pass-plugin=%cobra_pass -passes='cobra-simplify<verified;families=semilinear+bitwise+ghost+lifting;dying-cost;subterms;affine;narrow-roots;two-valued-selects;bit-intrinsics;wide-roots-shared;wide-roots-dominating;max-vars=16;min-ast-size=3;max-tree-nodes=48;timeout=5000>,dce' -S %s | FileCheck %s
; COBRA_PARAMS: families=semilinear+bitwise+ghost+lifting;dying-cost;subterms;affine;narrow-roots;two-valued-selects;bit-intrinsics;wide-roots-shared;wide-roots-dominating;max-vars=16;min-ast-size=3;max-tree-nodes=48;timeout=5000

declare i8 @llvm.ctpop.i8(i8)

; 1. Parity of all-same-bits `trunc(ashr %x, 63)` is always 0 (`0` or `8` set bits).
; CHECK-LABEL: @ctpop_all_same_bits_parity(
; CHECK-NOT: llvm.ctpop
; CHECK: ret i64 4
define i64 @ctpop_all_same_bits_parity(i64 %x) {
entry:
  %0 = ashr i64 %x, 63
  %1 = trunc i64 %0 to i8
  %2 = call i8 @llvm.ctpop.i8(i8 %1)
  %3 = shl i8 %2, 2
  %4 = and i8 %3, 4
  %5 = xor i8 %4, 4
  %6 = zext i8 %5 to i64
  ret i64 %6
}

; 2. Parity-only `ctpop.i8` over `{0xFA, 0x0A}` (popcounts 6 and 2, both even) collapses to constant 1.
; CHECK-LABEL: @ctpop_parity_two_valued_const(
; CHECK-NOT: llvm.ctpop
; CHECK: ret i8 1
define i8 @ctpop_parity_two_valued_const(i16 %flag) {
entry:
  %0 = and i16 %flag, 1
  %1 = shl i16 %0, 4
  %2 = zext i16 %1 to i64
  %3 = add i64 %2, 5816460538
  %4 = trunc i64 %3 to i8
  %5 = call i8 @llvm.ctpop.i8(i8 %4)
  %6 = and i8 %5, 1
  %7 = xor i8 %6, 1
  ret i8 %7
}

; 3. Negative test: unrestricted general `ctpop.i8` (not parity-only, not all-same-bits) stays intact.
; CHECK-LABEL: @ctpop_general_preserved(
; CHECK: call i8 @llvm.ctpop.i8(i8 %x)
; CHECK: ret i8
define i8 @ctpop_general_preserved(i8 %x) {
entry:
  %0 = call i8 @llvm.ctpop.i8(i8 %x)
  %1 = add i8 %0, 3
  %2 = xor i8 %1, 5
  ret i8 %2
}

; 4. Shared `i1` select + sext collapse (`DCF1F9C39CA4FD0C` tail) -> single `select`.
; CHECK-LABEL: @shared_i1_select_sext(
; CHECK-NOT: sext i1
; CHECK-NOT: and i64
; CHECK: select i1 %cond, i64 8589934590, i64 0
; CHECK: ret i64
define i64 @shared_i1_select_sext(i32 %x) {
entry:
  %cond = icmp sgt i32 %x, -1
  %0 = select i1 %cond, i64 -4294967297, i64 0
  %1 = sext i1 %cond to i64
  %2 = shl i64 %1, 32
  %3 = xor i64 %2, -1
  %4 = and i64 %0, %3
  %5 = shl i64 %4, 1
  ret i64 %5
}

; 5. 1-bit equality `icmp` lowered to pure bitwise collapses obfuscated identity on `b = a ^ c`.
; CHECK-LABEL: @one_bit_eq_icmp_identity(
; CHECK-NOT: select i1
; CHECK-NOT: lshr i64 {{.*}}, 63
; CHECK: ret i64
define i64 @one_bit_eq_icmp_identity(i64 %a, i64 %b) {
entry:
  %0 = and i64 %a, 1
  %1 = and i64 %b, 1
  %2 = icmp eq i64 %0, %1
  %3 = select i1 %2, i64 0, i64 -9223372036854775808
  %4 = xor i64 %0, %1
  %5 = sub i64 0, %4
  %6 = xor i64 %4, %5
  %7 = lshr i64 %6, 1
  %8 = sub i64 %3, %7
  %9 = xor i64 %8, %6
  %10 = lshr i64 %9, 63
  %11 = or i64 %10, 514
  ret i64 %11
}
