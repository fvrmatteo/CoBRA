; RUN: opt -load-pass-plugin=%cobra_pass -passes='cobra-simplify<verified;affine;dying-cost;timeout=5000>' -S %s | FileCheck %s
; COBRA_PARAMS: affine;dying-cost;timeout=5000

; Acyclic PHI KnownBits refinement: LLVM's default `computeKnownBits` depth cap
; drops the 0/1 range of `%p`, hiding `%p + (%p ^ 1) == 1`.
; CHECK-LABEL: @acyclic_phi_zero_one(
; CHECK: merge:
; CHECK: ret i64 1
define i64 @acyclic_phi_zero_one(i1 %cond, i64 %x) {
entry:
  br i1 %cond, label %left, label %right
left:
  %s = lshr i64 %x, 63
  %z = select i1 %cond, i64 %s, i64 0
  br label %merge
right:
  br label %merge
merge:
  %p = phi i64 [ %z, %left ], [ 1, %right ]
  %notp = xor i64 %p, 1
  %andp = and i64 %p, %notp
  %sh = shl i64 %andp, 1
  %sum = add i64 %p, %notp
  %r = add i64 %sum, %sh
  ret i64 %r
}

; Negative: an unconstrained PHI must not fold `%p + (%p ^ 1)` to 1.
; CHECK-LABEL: @unconstrained_phi_kept(
; CHECK: merge:
; CHECK-NOT: ret i64 1
; CHECK: ret i64 %
define i64 @unconstrained_phi_kept(i1 %cond, i64 %a, i64 %b) {
entry:
  br i1 %cond, label %left, label %right
left:
  br label %merge
right:
  br label %merge
merge:
  %p = phi i64 [ %a, %left ], [ %b, %right ]
  %notp = xor i64 %p, 1
  %r = add i64 %p, %notp
  ret i64 %r
}
