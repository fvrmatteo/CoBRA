; A hash step `h = x * P` - `x` assembled from three values - is read again one
; block later through `x * 2P` (an optimiser folds `(x * P) << 1` into a product by
; `2P` once `P` is a constant), in a flag computed as
; `((x*2P | 2K) - (h ^ K)) ^ 1 + ((that << 1) & 2)`, which is `h + K + 1`; the
; branch index that follows is picked by `flag == 0`.
;
; Read linearly, `x * P` and `x * 2P` are two unrelated products under bitwise
; operators. With the readings a host enables, the index's `select` is then
; rewritten over the products and what `x` is assembled from - `select(t == -1,
; 1150, 0)` with `t` the obfuscated difference - and the flag never becomes
; `h + K + 1`. With `products=shared-leaf` the two products are one: `x * 2P` is
; written `h << 1`, `h` is a leaf of every tree, and the flag and the branch are
; functions of `h` alone.
;
; RUN: opt -load-pass-plugin=%cobra_pass -passes='cobra-simplify<verified;COBRA_PARAMS>' -S %s | FileCheck %s
; COBRA_PARAMS: products=shared-leaf;sweep;boolean;strategy=race;families=semilinear+bitwise;timeout=10000;max-vars=10;propagate-constants;subterms;affine;narrow-roots;two-valued-selects;bit-intrinsics;max-budget-scale=2
;
; CHECK-LABEL: @hash_check(
; CHECK: %h = mul i64 {{%[^,]+}}, 1099511628211{{(, !cobra.mba ![0-9]+)?$}}
; CHECK-LABEL: check:
; CHECK-NOT: mul i64
; CHECK: [[F:%.*]] = add i64 %h, 2212647683481811901
; CHECK-NOT: mul i64
; CHECK: icmp eq i64 [[F]], 0
; CHECK-LABEL: exit:
define i64 @hash_check(i32 %w, i16 %lo, i64 %top, ptr %out, i1 %again) {
entry:
  %652 = lshr i32 %w, 16
  %653 = xor i32 %652, 13930
  %n = zext nneg i32 %653 to i64
  %654 = shl i32 %w, 16
  %655 = zext i16 %lo to i32
  %656 = or disjoint i32 %654, %655
  %657 = xor i32 %656, 842596352
  %658 = zext i32 %657 to i64
  %659 = shl nuw nsw i64 %n, 32
  %660 = or disjoint i64 %659, %658
  %661 = shl nuw i64 %top, 48
  %662 = or disjoint i64 %660, %661
  %x = xor i64 %662, 8137224629995820241
  %h = mul i64 %x, 1099511628211
  %664 = xor i64 %h, 8137224629995820241
  %665 = and i64 %664, %662
  %666 = xor i64 %665, %664
  %667 = add i64 %666, %665
  store i64 %667, ptr %out, align 1
  %c0 = trunc i64 %h to i16
  %c1 = xor i16 %c0, -4559
  %p1 = getelementptr i8, ptr %out, i64 8
  store i16 %c1, ptr %p1, align 1
  %668 = lshr i64 %664, 16
  %669 = trunc i64 %668 to i16
  %670 = xor i16 %669, 12857
  %p2 = getelementptr i8, ptr %out, i64 10
  store i16 %670, ptr %p2, align 1
  br i1 %again, label %check, label %exit

check:
  %689 = xor i64 %h, 2212647683481811900
  %690 = mul i64 %x, 2199023256422
  %s = or i64 %690, 4425295366963623800
  %691 = sub i64 %s, %689
  %692 = xor i64 %691, 1
  %693 = shl i64 %691, 1
  %t = and i64 %693, 2
  %694 = add i64 %t, %692
  %695 = xor i64 %694, -2990745181865498969
  %p3 = getelementptr i8, ptr %out, i64 16
  store i64 %695, ptr %p3, align 1
  %696 = trunc i64 %695 to i32
  %697 = xor i32 %696, 9895
  %698 = lshr i32 %696, 16
  %699 = xor i32 %698, 19762
  %700 = xor i32 %699, %697
  %701 = lshr i32 %700, 1
  %702 = and i32 %700, 1
  %703 = add i32 %699, %697
  %704 = add i32 %703, %702
  %705 = lshr i32 %704, 1
  %706 = add nuw i32 %705, %701
  %sh32 = lshr i64 %694, 32
  %sh48 = lshr i64 %694, 48
  %or = or i64 %sh48, %sh32
  %707 = trunc nuw i64 %or to i32
  %n43707 = or i32 %706, %707
  %708 = add i32 %n43707, -1
  %cmp = icmp eq i64 %694, 0
  %wide = zext i1 %cmp to i16
  %709 = or disjoint i16 %wide, -15960
  %p4 = getelementptr i8, ptr %out, i64 24
  store i16 %709, ptr %p4, align 1
  %710 = lshr i32 %708, 1
  %711 = xor i32 %710, 1073741823
  %712 = sub i32 0, %n43707
  %713 = lshr i32 %712, 1
  %714 = sub nsw i32 %711, %713
  %715 = select i1 %cmp, i32 2147483647, i32 %714
  %716 = shl i32 %715, 1
  %717 = and i32 %716, 1150
  %718 = zext nneg i32 %717 to i64
  ret i64 %718

exit:
  ret i64 -1
}
