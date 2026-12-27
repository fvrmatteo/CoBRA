; RUN: opt -load-pass-plugin=%cobra_pass -passes='cobra-simplify<verified;sweep;boolean;affine;wide-roots-shared;wide-roots-dominating;dying-cost;max-vars=4;families=semilinear+bitwise;timeout=5000>' -S %s | FileCheck %s
; COBRA_PARAMS: sweep;affine;wide-roots-shared;wide-roots-dominating;dying-cost;max-vars=4;families=semilinear+bitwise;timeout=5000

; Full-width demanded slice + high-bit pruning over `ByteGepIntBase` sum group:
; `gep (gep (inttoptr (lshr %t, 32)), (and (ashr %t, 31), -4294967296)), %rcx`
; simplifies to `gep (inttoptr (sext (trunc (lshr %t, 32)))), %rcx`.
; CHECK-LABEL: @gep_sign_ext_slice(
; CHECK-NOT: ashr exact i64
; CHECK: trunc i64 {{.*}} to i32
; CHECK: sext i32 {{.*}} to i64
; CHECK: inttoptr i64 {{.*}} to ptr
; CHECK: getelementptr i8, ptr {{.*}}, i64 %rcx
; CHECK: ret ptr
define ptr @gep_sign_ext_slice(i64 %x, i64 %rcx) {
  %a = and i64 %x, 4244594748
  %s = shl nuw i64 %a, 32
  %t = add i64 %s, -4948158429320445952
  %lo = lshr exact i64 %t, 32
  %hi0 = ashr exact i64 %t, 31
  %hi = and i64 %hi0, -4294967296
  %p0 = inttoptr i64 %lo to ptr
  %p1 = getelementptr i8, ptr %p0, i64 %hi
  %p2 = getelementptr i8, ptr %p1, i64 %rcx
  ret ptr %p2
}

; Obfuscated 32->64 sign extension via select + known-zero mask collapses via
; full-width demanded slice + high-bit pruning.
; CHECK-LABEL: @select_sign_ext_slice(
; CHECK-NOT: select i1
; CHECK: trunc i64 {{.*}} to i32
; CHECK: sext i32 {{.*}} to i64
; CHECK: inttoptr i64 {{.*}} to ptr
; CHECK: getelementptr i8, ptr {{.*}}, i64 %rcx
; CHECK: ret ptr
define ptr @select_sign_ext_slice(i64 %x, i64 %rcx) {
  %a = and i64 %x, 4244594748
  %sub = add nsw i64 %a, -1152082912
  %lo = and i64 %sub, 4294966396
  %cmp = icmp ult i64 %sub, 2147483648
  %hi = select i1 %cmp, i64 0, i64 -4294967296
  %full = or disjoint i64 %hi, %lo
  %p0 = inttoptr i64 %full to ptr
  %p1 = getelementptr i8, ptr %p0, i64 %rcx
  ret ptr %p1
}
