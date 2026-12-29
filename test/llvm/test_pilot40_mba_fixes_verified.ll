; RUN: opt -load-pass-plugin=%cobra_pass -passes='cobra-simplify<verified;boolean;affine;narrow-roots;two-valued-selects;dying-cost;timeout=10000>' -S %s | FileCheck %s
; COBRA_PARAMS: boolean;affine;narrow-roots;two-valued-selects;dying-cost;timeout=10000

declare i64 @llvm.smax.i64(i64, i64)

; 1. Low-bit rounding shift identity (cobra-core-gap):
; `(((x + 59378) + (x & 1)) >>u 1) & 1 == ((x + 3) >>u 1) & 1`.
; CHECK-LABEL: @low_bit_rounding_shift(
; CHECK-NOT: and i64 %x, 1
; CHECK: add i64 %x, 3
; CHECK: lshr i64 {{.*}}, 1
; CHECK: ret i1
define i1 @low_bit_rounding_shift(i64 %x) {
  %a = add i64 %x, 59378
  %b = and i64 %x, 1
  %c = add i64 %a, %b
  %d = lshr i64 %c, 1
  %r = trunc i64 %d to i1
  ret i1 %r
}

; 2. Adjacent-bit XOR carry under single-bit demanded mask (cobra-core-gap):
; `(((x - 32) >>u 7) ^ ((x - 32) >>u 6)) & 1 == ((x + 32) >>u 7) & 1`.
; CHECK-LABEL: @adjacent_bit_xor_carry(
; CHECK-NOT: xor i64
; CHECK: add i64 %x, 32
; CHECK: lshr i64 {{.*}}, 7
; CHECK: ret i1
define i1 @adjacent_bit_xor_carry(i64 %x) {
  %d = add i64 %x, -32
  %s7 = lshr i64 %d, 7
  %s6 = lshr i64 %d, 6
  %x1 = xor i64 %s7, %s6
  %r = trunc i64 %x1 to i1
  ret i1 %r
}

; 3. Scaled adjacent-shift subtraction (cobra-pass-miss):
; `(((x >> 3) & 2047) - ((x >> 4) & 1023)) & 4095 == ((x >> 4) & 1023)`?
; Actually `((x >> 3) & 2047) - ((x >> 4) & 1023)` is `((x >> 4) & 1023) + ((x >> 3) & 1)`?
; Wait: test exact scaled difference `((x >> 3) & 0x7FE) - ((x >> 4) & 0x3FF)` == `(x >> 4) & 0x3FF`.
; CHECK-LABEL: @scaled_adjacent_shift_sub(
; CHECK-NOT: sub i64
; CHECK: lshr i64 %x, 4
; CHECK: and i64 {{.*}}, 1023
; CHECK: ret i64
define i64 @scaled_adjacent_shift_sub(i64 %x) {
  %s3 = lshr i64 %x, 3
  %m3 = and i64 %s3, 2046
  %s4 = lshr i64 %x, 4
  %m4 = and i64 %s4, 1023
  %diff = sub i64 %m3, %m4
  ret i64 %diff
}

; 4. Branchless MSB zero-test `((-((x & 0x3FFFFFFF) * 2)) >>u 63)` == `(x & 0x3FFFFFFF) != 0`.
; CHECK-LABEL: @branchless_msb_zero_test(
; CHECK-NOT: sub i64 0
; CHECK-NOT: lshr i64
; CHECK: icmp ne i64
; CHECK: ret i64
define i64 @branchless_msb_zero_test(i64 %x) {
  %m = and i64 %x, 1073741823
  %sh = shl i64 %m, 1
  %neg = sub i64 0, %sh
  %top = lshr i64 %neg, 63
  ret i64 %top
}

; 5. Sign-bit demanded propagation through `icmp sgt %, -1` + `smax(X, 0) - X`
; when `X` cannot be `INT64_MIN`: `smax(X, 0) - X` is always `>= 0`, so sign bit is 0.
; CHECK-LABEL: @smax_sub_nonneg_sign_bit(
; CHECK-NOT: llvm.smax
; CHECK-NOT: select
; CHECK: freeze i64 %a
; CHECK: ret i64
define i64 @smax_sub_nonneg_sign_bit(i32 %x, i64 %a, i64 %b) {
  %z = zext i32 %x to i64
  %s = sub i64 %z, 100
  %mx = call i64 @llvm.smax.i64(i64 %s, i64 0)
  %d = sub i64 %mx, %s
  %nonneg = icmp sgt i64 %d, -1
  %r = select i1 %nonneg, i64 %a, i64 %b
  ret i64 %r
}

; Negative 5b: when `X` MAY be `INT64_MIN`, `smax(INT64_MIN, 0) - INT64_MIN` wraps
; to `INT64_MIN` (sign bit 1!), so `icmp sgt %d, -1` MUST NOT fold to `true`
; (it is equivalent to `x != INT64_MIN`).
; CHECK-LABEL: @smax_sub_intmin_possible_kept(
; CHECK-NOT: ret i1 true
; CHECK: icmp ne i64 %x, -9223372036854775808
; CHECK: ret i1
define i1 @smax_sub_intmin_possible_kept(i64 %x) {
  %mx = call i64 @llvm.smax.i64(i64 %x, i64 0)
  %d = sub i64 %mx, %x
  %nonneg = icmp sgt i64 %d, -1
  ret i1 %nonneg
}

; 6. Compound `select(cmp, 2048, 0) >> 11` combined with XOR/AND:
; `IsCondition` must not swallow the `lshr` whole so the comparison merges cleanly.
; CHECK-LABEL: @shifted_select_condition_merge(
; CHECK-NOT: lshr i64
; CHECK: icmp eq i64 %x, %y
; CHECK: ret i1
define i1 @shifted_select_condition_merge(i64 %x, i64 %y) {
  %c = icmp eq i64 %x, %y
  %s = select i1 %c, i64 2048, i64 0
  %sh = lshr i64 %s, 11
  %x1 = xor i64 %sh, 1
  %x2 = xor i64 %x1, 1
  %r = trunc i64 %x2 to i1
  ret i1 %r
}

; 7. Sign-extension reconstruction: `((zext i32 %v) ^ 0x80000000) - 0x80000000` -> `sext i32 %v to i64`.
; CHECK-LABEL: @sext_reconstruction(
; CHECK-NOT: xor i64
; CHECK-NOT: add i64
; CHECK: sext i32 %v to i64
; CHECK: ret i64
define i64 @sext_reconstruction(i32 %v) {
  %z = zext i32 %v to i64
  %s = lshr i64 %z, 31
  %n = sub i64 0, %s
  %lo = or i64 %n, 2147483647
  %hi = or i64 %z, -4294967296
  %r = and i64 %lo, %hi
  ret i64 %r
}

; 8. Narrow bit-0 two-valued select reconstruction (even when apart is 1 bit):
; `((zext i8 %v) & 1) * 65536 + 12345` -> `trunc i8 %v to i1` + `select` (2 ops).
; CHECK-LABEL: @narrow_bit0_select(
; CHECK-NOT: mul i64
; CHECK: trunc i8 %v to i1
; CHECK: select i1 {{.*}}, i64 77881, i64 12345
; CHECK: ret i64
define i64 @narrow_bit0_select(i8 %v) {
  %z = zext i8 %v to i64
  %s = add i64 %z, 2
  %b = and i64 %s, 1
  %m = mul i64 %b, 65536
  %a = add i64 %m, 12345
  ret i64 %a
}

; 9. Shared-cut with known-one bits on a phi leaf (`step-56` reproducer):
; `(a & b) + ~(a + b)` under `dying=3` and 32-bit demanded mask simplifies to
; `~(a | b)` (2 ops), eliding the redundant `and _, 3153846267` via compound
; known-zero bits + root demanded mask.
; CHECK-LABEL: @shared_cut_known_one_bits(
; CHECK-NOT: xor i64 %sum, -1
; CHECK-NOT: and i64 {{.*}}, 3153846267
; CHECK: or i64 %a, %b
; CHECK: xor i64 {{.*}}, -1
; CHECK: ret i32
define i32 @shared_cut_known_one_bits(i1 %cond, i64 %a, i64 %x, i64 %y, ptr %sink) {
entry:
  br i1 %cond, label %bb1, label %bb2
bb1:
  %x0 = and i64 %x, 4294967295
  %x1 = or i64 %x0, 1141121028
  br label %merge
bb2:
  %y0 = and i64 %y, 4294967295
  %y1 = or i64 %y0, 1141121028
  br label %merge
merge:
  %b = phi i64 [ %x1, %bb1 ], [ %y1, %bb2 ]
  %and = and i64 %a, %b
  %sum = add i64 %a, %b
  store i64 %sum, ptr %sink
  %not = xor i64 %sum, -1
  %res = add i64 %and, %not
  %tr = trunc i64 %res to i32
  ret i32 %tr
}

; 10. 64-bit RCR-1 carry-select normalization (eliminates SMT timeouts):
; `or(lshr(add(a, b), 1), select(ult(add(a, b), b), 1<<63, 0))` == `(a & b) + ((a ^ b) >>u 1)`.
; Combining it with `- ((a & b) + ((a ^ b) >>u 1))` cancels to 0 without timing out.
; CHECK-LABEL: @rcr1_carry_select_cancels(
; CHECK-NOT: icmp
; CHECK-NOT: select
; CHECK: ret i64 0
define i64 @rcr1_carry_select_cancels(i64 %a, i64 %b) {
  %sum = add i64 %a, %b
  %half = lshr i64 %sum, 1
  %carry = icmp ult i64 %sum, %b
  %top = select i1 %carry, i64 -9223372036854775808, i64 0
  %rcr = or i64 %half, %top
  %and = and i64 %a, %b
  %xor = xor i64 %a, %b
  %xhalf = lshr i64 %xor, 1
  %avg = add i64 %and, %xhalf
  %diff = sub i64 %rcr, %avg
  ret i64 %diff
}

; 11. 64-bit RCR-1 with canonical `icmp ugt %a, ~C` and `shl(zext(carry), 63)`:
; CHECK-LABEL: @rcr1_ugt_not_const_cancels(
; CHECK-NOT: icmp
; CHECK-NOT: zext
; CHECK: ret i64 0
define i64 @rcr1_ugt_not_const_cancels(i64 %a) {
  %sum = add i64 %a, 123456789
  %half = lshr i64 %sum, 1
  %carry = icmp ugt i64 %a, -123456790
  %zc = zext i1 %carry to i64
  %top = shl i64 %zc, 63
  %rcr = or i64 %half, %top
  %and = and i64 %a, 123456789
  %xor = xor i64 %a, 123456789
  %xhalf = lshr i64 %xor, 1
  %avg = add i64 %and, %xhalf
  %diff = sub i64 %rcr, %avg
  ret i64 %diff
}
