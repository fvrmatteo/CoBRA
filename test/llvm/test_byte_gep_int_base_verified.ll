; RUN: opt -load-pass-plugin=%cobra_pass -passes='cobra-simplify<verified;affine;dying-cost;timeout=5000>' -S %s | FileCheck %s
; COBRA_PARAMS: affine;dying-cost;timeout=5000

; Byte-GEP chain over `inttoptr` read as integer addition:
; `((base + (k ^ K1)) ^ (k ^ ~K1)) + 2 * ((base + (k ^ K1)) & (k ^ ~K1)) + 265`
; simplifies to `inttoptr(base + 264)`.
; CHECK-LABEL: @byte_gep_mba(
; CHECK-NOT: xor i64
; CHECK-NOT: and i64
; CHECK: add i64 %base, 264
; CHECK: inttoptr i64 {{.*}} to ptr
; CHECK: ret ptr
define ptr @byte_gep_mba(i64 %base, i64 %k) {
  %k0 = xor i64 %k, -42950262786
  %k1 = xor i64 %k, 42950262785
  %s = add i64 %base, %k1
  %x = xor i64 %s, %k0
  %a = and i64 %s, %k0
  %c = shl i64 %a, 1
  %p0 = inttoptr i64 %x to ptr
  %p1 = getelementptr i8, ptr %p0, i64 %c
  %p2 = getelementptr i8, ptr %p1, i64 265
  ret ptr %p2
}

; Negative (no-op ping-pong guard): a 1-step `gep i8, (inttoptr %a), %b` must
; remain a `getelementptr` rather than rewriting to `inttoptr(add %a, %b)`.
; CHECK-LABEL: @single_step_byte_gep_kept(
; CHECK-NEXT: %p0 = inttoptr i64 %a to ptr
; CHECK-NEXT: %p1 = getelementptr i8, ptr %p0, i64 %b
; CHECK-NEXT: ret ptr %p1
define ptr @single_step_byte_gep_kept(i64 %a, i64 %b) {
  %p0 = inttoptr i64 %a to ptr
  %p1 = getelementptr i8, ptr %p0, i64 %b
  ret ptr %p1
}
