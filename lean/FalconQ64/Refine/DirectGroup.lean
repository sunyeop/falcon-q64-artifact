/-
Rust signer (grouped direct leaf sampler): deterministic refinement of
`implementation/rust/src/direct_group.rs` and `LeafGroup::draw` (`signing/mod.rs`) against
`Spec/DirectGroup.lean` and `Spec/DirectCode.lean`.

Main theorems (end of the file), proving the `Prop`s of `Spec/DirectCode.lean` verbatim:
* `descriptor_spec_holds`, `decode_block_spec_holds`,
* `draw_one_spec_holds`, `draw_pair_spec_holds`,
* `leafgroup_draw_spec_holds`.

Function-level refinements (Hoare triples on the extracted `falcon_scalar` declarations):
`high_product_spec`, `endpoint_spec`, `descriptor_loop_spec`, `descriptor_triple`,
`decode_block_loop_spec`, `decode_block_triple`, `reserve_spec`, `draw_one_triple`,
`draw_pair_triple`, `leafgroup_draw_triple`.
Constants: `startsArray_val` (`STARTS_512`, `STARTS_1024` are `Spec.DirectGroup.startsList`),
`block_constants`; the polynomial words and the two isigma bounds `13306513097844322492`,
`7359186146747302452` enter `endpoint_spec` and `draw_pair_triple` literally.

No checked operation overflows (every `step` discharges the extracted overflow/underflow check):
* `descriptor`: the loop additions (`index ≤ 35`, `start ≤ 16384`), `starts[i] - starts[i-1]`
  (`STARTS` increasing, `Cert.DirectDecoder.starts_mono`), `18 - index/2`, `256 - radius`, and
  `prefix - (start << 6)` (`64 · starts(cellIndex) ≤ prefix`, `Cert.DirectDecoder.cellIndex_spec`);
* `endpoint`: `q0/q2/q4` subtractions (`high_product f c ≤ c`), `q2 + high_product(square, q4)`, and
  `q0 + high_product(square, …) ≤ 18446744073709550324` (`poly_lt`: the subtracted term
  `high_product(f, 399572145162490215)` dominates), `power + 44` (`power < 2^12`);
* `draw_one`: the `i32` output arithmetic (signed offset `±radius`, `|chosen| ≤ 18`);
* `decode_block`, `reserve`, `draw_pair`: index arithmetic and slice bounds.
No hypothesis on `width` is needed. The counter hypotheses `used + 1 < 2^32` / `used + 2 < 2^32`
of the statements are only used to identify the Rust `wrapping_add` with `ℕ` addition.
-/
import FalconQ64.Spec.DirectCode
import FalconQ64.Cert.DirectDecoder
import FalconQ64.Refine.Scalar

open Aeneas Aeneas.Std Result

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace FalconQ64.Refine.DirectGroup
open falcon_scalar FalconQ64.Spec.DirectGroup
open FalconQ64.Spec.DirectSigner (streamDelivers readerDelivers startsArray offsetByte descriptorWord
  CellsDecoded)

/-! ### Generic helpers -/

theorem spec_of_eq {α : Type} {m : Result α} {x : α} (h : m = ok x) : m ⦃ y => y = x ⦄ := by
  rw [h]; try simp only [WP.spec_ok]

theorem lift_spec {α : Type} (x : α) : lift x ⦃ y => y = x ⦄ := spec_of_eq rfl

theorem select_spec (b : Bool) (x y : Std.U64) :
    direct_group.select b x y ⦃ r => r = if b then x else y ⦄ := spec_of_eq rfl

theorem select32_spec (b : Bool) (x y : Std.U32) :
    direct_group.select32 b x y ⦃ r => r = if b then x else y ⦄ := spec_of_eq rfl

theorem mask_spec (b : Bool) :
    direct_group.mask b ⦃ r => r = if b then core.num.U64.MAX else 0#u64 ⦄ := spec_of_eq rfl

theorem uses_neighbor_spec (r h l s : Std.U64) :
    direct_group.uses_neighbor r h l s ⦃ b => b = ((r < h) || ((r = h) && (s < l))) ⦄ := spec_of_eq rfl

/-- `direct_group::high_product`: `⌊a b / 2^64⌋`, never fails. -/
theorem high_product_spec (a b : Std.U64) :
    direct_group.high_product a b ⦃ r => r.val = highProduct a.val b.val ⦄ := by
  unfold direct_group.high_product
  simp only [lift]
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3, _⟩
  simp only [UScalar.cast_val_eq, hi3, hi2, core.convert.num.FromU128U64.from_val_eq,
    Nat.shiftRight_eq_div_pow, highProduct]
  apply Nat.mod_eq_of_lt
  have h : a.val * b.val < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' (by scalar_tac) (by scalar_tac)
  exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).2 h

theorem highProduct_lt_right (a b : ℕ) (ha : a < 2 ^ 64) : highProduct a b ≤ b := by
  unfold highProduct
  rw [Nat.div_le_iff_le_mul_add_pred (by norm_num)]
  have : a * b ≤ 2 ^ 64 * b := Nat.mul_le_mul_right _ ha.le
  nlinarith

theorem highProduct_le_left (a b : ℕ) (hb : b < 2 ^ 64) : highProduct a b ≤ a := by
  unfold highProduct
  rw [Nat.div_le_iff_le_mul_add_pred (by norm_num)]
  have : a * b ≤ a * 2 ^ 64 := Nat.mul_le_mul_left _ hb.le
  nlinarith

theorem highProduct_mono {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    highProduct a b ≤ highProduct a' b' :=
  Nat.div_le_div_right (Nat.mul_le_mul ha hb)

theorem ne_zero_iff32 (x : Std.U32) : (x != 0#u32) = decide (x.val ≠ 0) := by
  by_cases h : x.val = 0
  · have : x = 0#u32 := by scalar_tac
    simp [this]
  · have : x ≠ 0#u32 := by intro e; apply h; rw [e]; rfl
    simp [this, h]

theorem wshr_val (x : Std.U64) (s : Std.U32) :
    (core.num.U64.wrapping_shr x s).val = x.val / 2 ^ (s.val % 64) := by
  simp only [core.num.U64.wrapping_shr, UScalar.wrapping_shr, UScalar.val, UScalarTy.U64_numBits_eq]
  show (x.bv >>> (s.bv.toNat % 64)).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem wshl_val (x : Std.U64) (s : Std.U32) :
    (core.num.U64.wrapping_shl x s).val = x.val * 2 ^ (s.val % 64) % 2 ^ 64 := by
  simp only [core.num.U64.wrapping_shl, UScalar.wrapping_shl, UScalar.val, UScalarTy.U64_numBits_eq]
  show (x.bv <<< (s.bv.toNat % 64)).toNat = _
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem wsub32_val (x y : Std.U32) :
    (core.num.U32.wrapping_sub x y).val = (x.val + (2 ^ 32 - y.val)) % 2 ^ 32 := by
  rw [core.num.U32.wrapping_sub_val_eq]
  have hs32 : UScalar.size UScalarTy.U32 = 2 ^ 32 := by norm_num [U32.size, U32.numBits]
  rw [hs32]

theorem and_max_val (x : Std.U64) : (x &&& core.num.U64.MAX).val = x.val := by
  rw [UScalar.val_and]
  have hm : core.num.U64.MAX.val = 2 ^ 64 - 1 := rfl
  rw [hm, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (by scalar_tac)

theorem and_zero_val (x : Std.U64) : (x &&& 0#u64).val = 0 := by
  rw [UScalar.val_and]; simp

theorem fromU32Bool_val (b : Bool) : (core.convert.num.FromU32Bool.from b).val = if b then 1 else 0 := by
  cases b <;> rfl

theorem fromI32Bool_val (b : Bool) : (core.convert.num.FromI32Bool.from b).val = if b then 1 else 0 := by
  cases b <;> rfl

theorem fromU64U32_val (x : Std.U32) : (core.convert.num.FromU64U32.from x).val = x.val := by
  show (BitVec.setWidth UScalarTy.U64.numBits x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  apply Nat.mod_eq_of_lt
  have := x.bv.isLt
  simp only [UScalarTy.U64_numBits_eq, UScalarTy.U32_numBits_eq] at this ⊢
  omega

theorem xor_ones64 (x : ℕ) (hx : x < 2 ^ 64) : x ^^^ (2 ^ 64 - 1) = 2 ^ 64 - 1 - x := by
  have h1 := BitVec.toNat_xor (BitVec.ofNat 64 x) (BitVec.allOnes 64)
  rw [BitVec.xor_allOnes, BitVec.toNat_not, BitVec.toNat_allOnes, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx] at h1
  omega

/-- The mask form of the absolute value in `draw_one`, `(x ^ −f) + f` with `f ∈ {0, 1}`: `x` for
`f = 0`, `−x mod 2^64` for `f = 1`. -/
theorem mask_abs_val (x f : Std.U64) (hf : f.val ≤ 1) :
    (core.num.U64.wrapping_add (x ^^^ core.num.U64.wrapping_sub 0#u64 f) f).val =
      if f.val ≠ 0 then (2 ^ 64 - x.val) % 2 ^ 64 else x.val := by
  have hsz : UScalar.size UScalarTy.U64 = 2 ^ 64 := by norm_num [U64.size, U64.numBits]
  have hx : x.val < 2 ^ 64 := by scalar_tac
  rw [core.num.U64.wrapping_add_val_eq, UScalar.val_xor, core.num.U64.wrapping_sub_val_eq, hsz]
  have h0 : (0#u64 : Std.U64).val = 0 := rfl
  rw [h0]
  rcases (show f.val = 0 ∨ f.val = 1 by omega) with h | h
  · rw [h, if_neg (by omega)]
    simp only [Nat.zero_add, Nat.sub_zero, Nat.mod_self, Nat.xor_zero, Nat.add_zero]
    exact Nat.mod_eq_of_lt hx
  · rw [h, if_pos (by omega)]
    rw [show (0 + (2 ^ 64 - 1)) % 2 ^ 64 = 2 ^ 64 - 1 by norm_num, xor_ones64 _ hx]
    by_cases hx0 : x.val = 0
    · rw [hx0]; norm_num
    · rw [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - x.val < 2 ^ 64)]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega

/-- The second mask form, `(x ^ m) − m` with `m = −f`, `f ∈ {0, 1}`: the same value. -/
theorem mask_abs_sub_val (x f : Std.U64) (hf : f.val ≤ 1) :
    (core.num.U64.wrapping_sub (x ^^^ core.num.U64.wrapping_sub 0#u64 f)
      (core.num.U64.wrapping_sub 0#u64 f)).val =
      if f.val ≠ 0 then (2 ^ 64 - x.val) % 2 ^ 64 else x.val := by
  have hsz : UScalar.size UScalarTy.U64 = 2 ^ 64 := by norm_num [U64.size, U64.numBits]
  have hx : x.val < 2 ^ 64 := by scalar_tac
  rw [core.num.U64.wrapping_sub_val_eq, UScalar.val_xor, core.num.U64.wrapping_sub_val_eq, hsz]
  have h0 : (0#u64 : Std.U64).val = 0 := rfl
  rw [h0]
  rcases (show f.val = 0 ∨ f.val = 1 by omega) with h | h
  · rw [h, if_neg (by omega)]
    simp only [Nat.zero_add, Nat.sub_zero, Nat.mod_self, Nat.xor_zero]
    omega
  · rw [h, if_pos (by omega)]
    rw [show (0 + (2 ^ 64 - 1)) % 2 ^ 64 = 2 ^ 64 - 1 by norm_num, xor_ones64 _ hx]
    by_cases hx0 : x.val = 0
    · rw [hx0]; norm_num
    · rw [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - x.val < 2 ^ 64)]
      omega

theorem u64_hcast_small (x : Std.U64) (h : x.val < 2 ^ 31) : (UScalar.hcast .I32 x).val = (x.val : ℤ) := by
  rw [UScalar.hcast_val_eq]
  simp only [IScalarTy.I32_numBits_eq]
  rw [Int.bmod_def]
  have h1 : ((x.val : ℤ)) % (2 ^ 32 : ℕ) = x.val := Int.emod_eq_of_lt (by omega) (by push_cast; omega)
  push_cast at h1 ⊢
  rw [h1]
  split_ifs with hh
  · rfl
  · exfalso; apply hh; omega

theorem u32_hcast_small (x : Std.U32) (h : x.val < 2 ^ 31) : (UScalar.hcast .I32 x).val = (x.val : ℤ) := by
  rw [UScalar.hcast_val_eq]
  simp only [IScalarTy.I32_numBits_eq]
  rw [Int.bmod_def]
  have h1 : ((x.val : ℤ)) % (2 ^ 32 : ℕ) = x.val := Int.emod_eq_of_lt (by omega) (by push_cast; omega)
  push_cast at h1 ⊢
  rw [h1]
  split_ifs with hh
  · rfl
  · exfalso; apply hh; omega

theorem bv_not_toInt (x : BitVec 32) : (~~~x).toInt = -x.toInt - 1 := by
  rw [BitVec.toInt_not, BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  rw [Int.bmod_def]
  split_ifs <;> omega

/-- `x &&& y` for a mask `y ∈ {0, -1}`. -/
theorem i32_and_val (x y : Std.I32) (hy : y.val = 0 ∨ y.val = -1) :
    (x &&& y).val = if y.val = 0 then 0 else x.val := by
  rcases hy with h | h
  · have hb : y.bv = 0 := BitVec.eq_of_toInt_eq (by rw [IScalar.bv_toInt_eq, h]; rfl)
    show (x.bv &&& y.bv).toInt = _
    rw [hb, if_pos h]; simp
  · have hb : y.bv = BitVec.allOnes _ := BitVec.eq_of_toInt_eq (by rw [IScalar.bv_toInt_eq, h]; rfl)
    show (x.bv &&& y.bv).toInt = _
    rw [hb, if_neg (by omega), BitVec.and_allOnes]; rfl

/-- `x ^^^ y` for a mask `y ∈ {0, -1}`. -/
theorem i32_xor_val (x y : Std.I32) (hy : y.val = 0 ∨ y.val = -1) :
    (x ^^^ y).val = if y.val = 0 then x.val else -x.val - 1 := by
  rcases hy with h | h
  · have hb : y.bv = 0 := BitVec.eq_of_toInt_eq (by rw [IScalar.bv_toInt_eq, h]; rfl)
    show (x.bv ^^^ y.bv).toInt = _
    rw [hb, if_pos h]; simp
  · have hb : y.bv = BitVec.allOnes _ := BitVec.eq_of_toInt_eq (by rw [IScalar.bv_toInt_eq, h]; rfl)
    show (x.bv ^^^ y.bv).toInt = _
    rw [hb, if_neg (by omega), BitVec.xor_allOnes]
    exact bv_not_toInt x.bv

theorem array_set_getD {α : Type} {N : Std.Usize} (a : Std.Array α N) (i : Std.Usize) (x : α) (k : ℕ)
    (d : α) (hi : i.val < a.length) :
    (a.set i x).val.getD k d = if k = i.val then x else a.val.getD k d := by
  have hi' : i.val < a.val.length := hi
  rw [Std.Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set, List.getD_eq_getElem?_getD]
  by_cases h : k = i.val
  · rw [if_pos h.symm, if_pos hi', if_pos h]; rfl
  · rw [if_neg (Ne.symm h), if_neg h]

/-! ### Constants -/

/-- The extracted layouts are the interval layouts of the specification. -/
theorem startsArray_val (deg : FalconQ64.Spec.Degree) :
    (startsArray deg).val.map (·.val) = startsList deg := by
  cases deg
  · unfold startsArray direct_group.STARTS_512; rfl
  · unfold startsArray direct_group.STARTS_1024; rfl

theorem startsArray_get (deg : FalconQ64.Spec.Degree) (i : ℕ) (h : i < (startsArray deg).val.length) :
    ((startsArray deg).val[i]'h).val = starts deg i := by
  have h2 : i < (startsList deg).length := by
    rw [← startsArray_val deg, List.length_map]; exact h
  unfold starts
  rw [List.getD_eq_getElem _ _ h2, ← List.getElem_of_eq (startsArray_val deg) (by simpa using h),
    List.getElem_map]

theorem starts_small (deg : FalconQ64.Spec.Degree) (j : ℕ) (hj : j ≤ 22) : starts deg j = j := by
  interval_cases j <;> cases deg <;> rfl

theorem starts_le (deg : FalconQ64.Spec.Degree) (j : ℕ) (hj : j ≤ 36) : starts deg j ≤ 16384 := by
  have := Cert.DirectDecoder.starts_mono deg hj (le_refl 36)
  rw [Cert.DirectDecoder.starts_last] at this; exact this

/-! ### `descriptor` and `decode_block` -/

/-- The interval count of `descriptor`'s loop after the thresholds `23 … k-1`. -/
def idxAt (deg : FalconQ64.Spec.Degree) (c k : ℕ) : ℕ :=
  min c 22 + ((List.range (k - 23)).filter fun i => starts deg (23 + i) ≤ c).length

theorem idxAt_le (deg : FalconQ64.Spec.Degree) (c k : ℕ) : idxAt deg c k ≤ 22 + (k - 23) := by
  unfold idxAt
  have := List.length_filter_le (fun i => decide (starts deg (23 + i) ≤ c)) (List.range (k - 23))
  rw [List.length_range] at this
  omega

theorem idxAt_succ (deg : FalconQ64.Spec.Degree) (c k : ℕ) (hk : 23 ≤ k) :
    idxAt deg c (k + 1) = idxAt deg c k + (if starts deg k ≤ c then 1 else 0) := by
  unfold idxAt
  rw [show k + 1 - 23 = (k - 23) + 1 by omega, List.range_succ, List.filter_append,
    List.length_append]
  have e : 23 + (k - 23) = k := by omega
  by_cases h : starts deg k ≤ c
  · simp [List.filter, e, h]; omega
  · simp [List.filter, e, h]

theorem idxAt_hit (deg : FalconQ64.Spec.Degree) (c k : ℕ) (hk : 23 ≤ k) (hk36 : k < 36)
    (h : starts deg k ≤ c) : idxAt deg c k = k - 1 := by
  unfold idxAt
  have hall : ((List.range (k - 23)).filter fun i => starts deg (23 + i) ≤ c) = List.range (k - 23) := by
    apply List.filter_eq_self.2
    intro i hi
    have hi' := List.mem_range.1 hi
    have := Cert.DirectDecoder.starts_mono deg (show 23 + i ≤ k by omega) (by omega)
    simp only [decide_eq_true_eq]
    omega
  have h23 : starts deg 23 = 24 := by cases deg <;> rfl
  have := Cert.DirectDecoder.starts_mono deg (show 23 ≤ k by omega) (by omega)
  rw [hall, List.length_range]; omega

/-- The loop of `direct_group::descriptor`: the interval index and its
start cell. -/
theorem descriptor_loop_spec (deg : FalconQ64.Spec.Degree) (cell : Std.U32) (first : Std.U32)
    (hf : first.val = min cell.val 22) :
    direct_group.descriptor_loop { start := 23#usize, «end» := 36#usize } (startsArray deg) cell first first
      ⦃ r => r.1.val = idxAt deg cell.val 36 ∧ r.2.val = starts deg (idxAt deg cell.val 36) ⦄ := by
  unfold direct_group.descriptor_loop
  apply loop.spec_decr_nat (fun x => 36 - x.1.start.val)
    (fun x => x.1.end = 36#usize ∧ 23 ≤ x.1.start.val ∧ x.1.start.val ≤ 36 ∧
      x.2.1.val = idxAt deg cell.val x.1.start.val ∧
      x.2.2.val = starts deg (idxAt deg cell.val x.1.start.val))
  · rintro ⟨iter, index, start⟩ ⟨hend, hst1, hst2, hidx, hstart⟩
    simp only at hend hst1 hst2 hidx hstart
    unfold direct_group.descriptor_loop.body
    step as ⟨x, iter', x_post, hend'⟩
    by_cases hlt : iter.start.val < 36
    · have hlt' : iter.start.val < iter.end.val := by rw [hend]; simpa using hlt
      simp only [hlt', ite_true] at x_post
      obtain ⟨rfl, hst'⟩ := x_post
      simp only
      have hlen : (startsArray deg).val.length = 36 := by simp
      have hil := idxAt_le deg cell.val iter.start.val
      have hsl := starts_le deg (idxAt deg cell.val iter.start.val) (by omega)
      step as ⟨i1, hi1⟩
      have hi1v : i1.val = starts deg iter.start.val := by rw [hi1]; exact startsArray_get deg _ _
      have hcmp : decide (cell ≥ i1) = decide (starts deg iter.start.val ≤ cell.val) := by
        simp only [decide_eq_decide, ge_iff_le, UScalar.le_equiv, hi1v]
      step with lift_spec as ⟨i2, hi2⟩
      have hi2v : i2.val = if starts deg iter.start.val ≤ cell.val then 1 else 0 := by
        rw [hi2, fromU32Bool_val, hcmp]; simp only [decide_eq_true_eq]
      have hi2l : i2.val ≤ 1 := by rw [hi2v]; split_ifs <;> omega
      step as ⟨index1, hidx1⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      have hi4v : i4.val = starts deg (iter.start.val - 1) := by
        rw [hi4]; simp only [hi3]; exact startsArray_get deg _ _
      have hmono := Cert.DirectDecoder.starts_mono deg (show iter.start.val - 1 ≤ iter.start.val by omega)
        (by omega)
      have hsk := starts_le deg iter.start.val (by omega)
      step as ⟨i5, hi5⟩
      step with select32_spec as ⟨i6, hi6⟩
      have hi6v : i6.val = if starts deg iter.start.val ≤ cell.val then
          starts deg iter.start.val - starts deg (iter.start.val - 1) else 0 := by
        rw [hi6, hcmp]
        by_cases h : starts deg iter.start.val ≤ cell.val
        · simp only [h, decide_true, ite_true]; rw [hi5, hi1v, hi4v]
        · simp only [h, decide_false, ite_false, Bool.false_eq_true]; rfl
      have hi6l : i6.val ≤ 16384 := by rw [hi6v]; split_ifs <;> omega
      step as ⟨start1, hst1'⟩
      try simp only [WP.spec_ok]
      refine ⟨by rw [hend', hend], by omega, by omega, ?_, ?_, by omega⟩
      · rw [hidx1, hidx, hi2v, hst', idxAt_succ deg _ _ hst1]
      · rw [hst1', hstart, hi6v, hst', idxAt_succ deg _ _ hst1]
        by_cases h : starts deg iter.start.val ≤ cell.val
        · rw [if_pos h, if_pos h, idxAt_hit deg _ _ hst1 hlt h,
            show iter.start.val - 1 + 1 = iter.start.val by omega]
          omega
        · rw [if_neg h, if_neg h]; simp
    · have hlt' : ¬ iter.start.val < iter.end.val := by rw [hend]; simpa using hlt
      simp only [hlt', ite_false] at x_post
      obtain ⟨rfl, hst'⟩ := x_post
      try simp only [WP.spec_ok]
      have : iter.start.val = 36 := by omega
      rw [this] at hidx hstart
      exact ⟨hidx, hstart⟩
  · have h23 : (23#usize : Std.Usize).val = 23 := rfl
    have e : idxAt deg cell.val 23 = min cell.val 22 := by simp [idxAt]
    refine ⟨rfl, by simp, by simp, ?_, ?_⟩
    · rw [h23, hf, e]
    · rw [h23, hf, e, starts_small deg _ (by omega)]

/-- `direct_group::descriptor`: the cell descriptor of a 20-bit prefix. -/
theorem descriptor_triple (deg : FalconQ64.Spec.Degree) («prefix» : Std.U32) (hp : «prefix».val < 2 ^ 20) :
    direct_group.descriptor «prefix» (startsArray deg) ⦃ w => w.val = descriptorWord deg «prefix».val ⦄ := by
  unfold direct_group.descriptor
  obtain ⟨hI36, hlo, hhi⟩ := Cert.DirectDecoder.cellIndex_spec deg _ hp
  step as ⟨cell, hcell, _⟩
  have hc : cell.val = «prefix».val / 64 := by rw [hcell, Nat.shiftRight_eq_div_pow]
  step with select32_spec as ⟨first, hfirst⟩
  have hfv : first.val = min cell.val 22 := by
    rw [hfirst]
    by_cases h : cell.val < 22
    · have : decide (cell < 22#u32) = true := by simp only [decide_eq_true_eq]; scalar_tac
      rw [this, if_pos rfl]; omega
    · have : decide (cell < 22#u32) = false := by simp only [decide_eq_false_iff_not]; scalar_tac
      rw [this]; simp only [Bool.false_eq_true, ite_false]; simp; omega
  step with descriptor_loop_spec deg cell first hfv as ⟨index, start, hidx, hst⟩
  have hI : index.val = cellIndex deg «prefix».val := by rw [hidx, hc]; rfl
  have hS : start.val = starts deg (cellIndex deg «prefix».val) := by rw [hst, hc]; rfl
  have hsl := starts_le deg (cellIndex deg «prefix».val) (by omega)
  step as ⟨i, hi, _⟩
  have hiv : i.val = cellIndex deg «prefix».val / 2 := by rw [hi, Nat.shiftRight_eq_div_pow, hI]
  have hil : i.val ≤ 17 := by omega
  step as ⟨radius, hrad⟩
  have hradv : radius.val = 18 - cellIndex deg «prefix».val / 2 := by rw [hrad, hiv]
  step as ⟨i1, hi1, _⟩
  have hi1v : i1.val = cellIndex deg «prefix».val % 2 := by
    rw [hi1, UScalar.val_and, hI]; exact Nat.and_one_is_mod _
  step as ⟨i2, hi2⟩
  step with select32_spec as ⟨offset, hoff⟩
  have hoffv : offset.val = offsetByte (cellIndex deg «prefix».val) := by
    rw [hoff, ne_zero_iff32, hi1v]
    unfold offsetByte
    by_cases h : cellIndex deg «prefix».val % 2 = 1
    · have h' : cellIndex deg «prefix».val % 2 ≠ 0 := by omega
      rw [if_pos h, if_pos (by simpa using h')]
      exact hradv
    · have h' : ¬ cellIndex deg «prefix».val % 2 ≠ 0 := by omega
      rw [if_neg h, if_neg (by simpa using h'), hi2, hradv]
  have hol : offset.val < 256 := by rw [hoffv]; exact FalconQ64.Spec.DirectSigner.offsetByte_lt _ hI36
  step as ⟨i3, hi3, _⟩
  step as ⟨i4, hi4, _⟩
  have hi4v : i4.val = 64 * starts deg (cellIndex deg «prefix».val) := by
    rw [hi4, Nat.shiftLeft_eq, hS, Nat.mod_eq_of_lt (by norm_num [U32.size, U32.numBits]; omega)]
    ring
  step as ⟨i5, hi5⟩
  try simp only [WP.spec_ok]
  rw [UScalar.val_or, hi5, hi4v, hi3]
  have hrow : «prefix».val - 64 * starts deg (cellIndex deg «prefix».val) < 2 ^ 24 := by omega
  have e3 : offset.val <<< 24 % U32.size = offset.val <<< 24 := by
    apply Nat.mod_eq_of_lt; rw [Nat.shiftLeft_eq]; norm_num [U32.size, U32.numBits]; omega
  rw [e3, ← Nat.shiftLeft_add_eq_or_of_lt hrow, Nat.shiftLeft_eq, hoffv]
  rfl

/-! ### Bytes of the block -/

/-- Little-endian value of a list of bytes. -/
def leVal : List (BitVec 8) → ℕ
  | [] => 0
  | b :: l => b.toNat + 256 * leVal l

theorem leVal_lt (l : List (BitVec 8)) : leVal l < 2 ^ (8 * l.length) := by
  induction l with
  | nil => simp [leVal]
  | cons b l ih =>
    simp only [leVal, List.length_cons]
    have := b.isLt
    rw [show 8 * (l.length + 1) = 8 * l.length + 8 by ring, pow_add]
    have h2 : 2 ^ (8 * l.length) * 2 ^ 8 = 256 * 2 ^ (8 * l.length) := by ring
    rw [h2]
    have : leVal l + 1 ≤ 2 ^ (8 * l.length) := ih
    nlinarith

theorem fromLEBytes_toNat (l : List (BitVec 8)) : (BitVec.fromLEBytes l).toNat = leVal l := by
  induction l with
  | nil => simp [BitVec.fromLEBytes, leVal]
  | cons b l ih =>
    rw [BitVec.fromLEBytes]
    simp only [BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, ih, leVal,
      List.length_cons]
    have hb := b.isLt
    have hl := leVal_lt l
    have h8 : 2 ^ 8 ≤ 2 ^ (8 * (l.length + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hlt : leVal l < 2 ^ (8 * (l.length + 1)) :=
      lt_of_lt_of_le hl (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ (8 * (l.length + 1))), Nat.mod_eq_of_lt hlt,
      Nat.shiftLeft_eq]
    have hlt2 : leVal l * 2 ^ 8 < 2 ^ (8 * (l.length + 1)) := by
      rw [show 8 * (l.length + 1) = 8 * l.length + 8 by ring, pow_add]
      exact Nat.mul_lt_mul_of_pos_right hl (by norm_num)
    rw [Nat.mod_eq_of_lt hlt2, Nat.lor_comm]
    have := Nat.shiftLeft_add_eq_or_of_lt (i := 8) (show b.toNat < 2 ^ 8 by omega) (leVal l)
    rw [Nat.shiftLeft_eq] at this
    omega

theorem leVal_map (l : List Std.U8) : leVal (l.map U8.bv) = FalconQ64.Spec.Storage.leValue (l.map (·.val)) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, leVal, FalconQ64.Spec.Storage.leValue, ih]; rfl

theorem from_le_bytes_val8 (w : Std.Array Std.U8 8#usize) :
    (core.num.U64.from_le_bytes w).val = FalconQ64.Spec.Storage.leValue (w.val.map (·.val)) := by
  simp only [core.num.U64.from_le_bytes, UScalar.val, BitVec.toNat_cast, fromLEBytes_toNat, leVal_map]

theorem ofArray_byte (a : Std.Array Std.U8 376#usize) (k : ℕ) (hk : k < 376) :
    (Block376.ofArray a).byte k = (a.val[k]'(by simp; omega)).val := by
  have hlen : a.val.length = 376 := by simp
  simp only [Block376.byte, hk, _root_.dite_true, Block376.ofArray, Block376.ofList]
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
  exact Nat.mod_eq_of_lt (by scalar_tac)

theorem slice_map (a : Std.Array Std.U8 376#usize) (start len : ℕ) (h : start + len ≤ 376) :
    (a.val.slice start (start + len)).map (·.val) =
      (List.range len).map fun j => (Block376.ofArray a).byte (start + j) := by
  have hlen : a.val.length = 376 := by simp
  apply List.ext_getElem
  · simp [List.slice, hlen]; omega
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h2
    rw [List.getElem_map, List.getElem_map, List.getElem_range, ofArray_byte _ _ (by omega)]
    simp [List.slice]

theorem leValue_replicate_zero (k : ℕ) : FalconQ64.Spec.Storage.leValue (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, FalconQ64.Spec.Storage.leValue, ih]

theorem leValue_append_zeros (l : List ℕ) (k : ℕ) :
    FalconQ64.Spec.Storage.leValue (l ++ List.replicate k 0) = FalconQ64.Spec.Storage.leValue l := by
  induction l with
  | nil => exact leValue_replicate_zero k
  | cons b l ih => simp only [List.cons_append, FalconQ64.Spec.Storage.leValue, ih]

/-- The loop of `direct_group::decode_block`: after the pair slots
`0 … k-1`, the cells `0 … 2k-1` hold the descriptors of their prefixes. -/
theorem decode_block_loop_spec (deg : FalconQ64.Spec.Degree) (bytes : Std.Array Std.U8 376#usize)
    (cells : Std.Array Std.U32 128#usize) (e : Std.Usize) (he : e.val = 64) :
    direct_group.decode_block_loop { start := 0#usize, «end» := e } bytes cells (startsArray deg)
      ⦃ r => CellsDecoded deg bytes r ⦄ := by
  unfold direct_group.decode_block_loop
  apply loop.spec_decr_nat (fun x => 64 - x.1.start.val)
    (fun x => x.1.end = e ∧ x.1.start.val ≤ 64 ∧
      ∀ k < 2 * x.1.start.val, (x.2.val.getD k 0#u32).val =
        descriptorWord deg (prefixOf (Block376.ofArray bytes) k))
  · rintro ⟨iter, cs⟩ ⟨hend, hst, hinv⟩
    simp only at hend hst hinv
    unfold direct_group.decode_block_loop.body
    step as ⟨x, iter', x_post, hend'⟩
    by_cases hlt : iter.start.val < 64
    · have hlt' : iter.start.val < iter.end.val := by rw [hend, he]; exact hlt
      simp only [hlt', ite_true] at x_post
      obtain ⟨rfl, hst'⟩ := x_post
      simp only [lift, bind_ok]
      step as ⟨at0, hat0⟩
      step*
      have hs2 : s2.val = bytes.val.slice at0.val (at0.val + 5) := by
        rw [s2_post, s1_post, Array.val_to_slice, i_post]
      have hs2len : s2.val.length = 5 := by
        rw [hs2]; simp [List.slice]; omega
      have hpair : (index_mut_back s2).val = s2.val ++ List.replicate 3 0#u8 := by
        rw [s_post2]; simp [List.setSlice!, Array.repeat_val, hs2len]
      generalize hpre : core.num.U64.from_le_bytes (index_mut_back s2) = prefixes
      have hP : prefixes.val = (Block376.ofArray bytes).prefixGroup iter.start.val := by
        rw [← hpre, from_le_bytes_val8, hpair, List.map_append, List.map_replicate]
        have h0 : ((0#u8 : Std.U8)).val = 0 := rfl
        rw [h0, leValue_append_zeros, hs2, slice_map _ _ _ (by omega)]
        simp only [Block376.prefixGroup, Block376.le, hat0, Nat.mod_eq_of_lt hlt]
      have hPl : prefixes.val < 2 ^ 40 := hP ▸ prefixGroup_lt _ _
      have hlo : (UScalar.cast .U32 (prefixes &&& 1048575#u64)).val = prefixes.val % 2 ^ 20 := by
        rw [UScalar.cast_val_eq, UScalar.val_and]
        have : (1048575#u64 : Std.U64).val = 2 ^ 20 - 1 := rfl
        rw [this, Nat.and_two_pow_sub_one_eq_mod]
        apply Nat.mod_eq_of_lt
        have := Nat.mod_lt prefixes.val (show 2 ^ 20 > 0 by norm_num)
        simp only [UScalarTy.U32_numBits_eq]; omega
      step with descriptor_triple deg (UScalar.cast .U32 (prefixes &&& 1048575#u64))
        (by rw [hlo]; exact Nat.mod_lt _ (by norm_num)) as ⟨w0, hw0⟩
      step as ⟨i4, hi4⟩
      step as ⟨cs1, hcs1⟩
      step as ⟨i5, hi5, _⟩
      have hi5v : i5.val = prefixes.val / 2 ^ 20 := by rw [hi5, Nat.shiftRight_eq_div_pow]
      have hhi : (UScalar.cast .U32 i5).val = prefixes.val / 2 ^ 20 := by
        rw [UScalar.cast_val_eq, hi5v]; apply Nat.mod_eq_of_lt
        simp only [UScalarTy.U32_numBits_eq]; omega
      step with descriptor_triple deg (UScalar.cast .U32 i5) (by rw [hhi]; omega) as ⟨w1, hw1⟩
      step as ⟨i8, hi8⟩
      step as ⟨cs2, hcs2⟩
      try simp only [WP.spec_ok]
      refine ⟨by rw [hend', hend], by omega, ?_, by omega⟩
      intro k hk
      rw [hst'] at hk
      have hcl : cs.length = 128 := by simp
      have hcl1 : cs1.length = 128 := by rw [hcs1]; simp
      rw [hcs2, array_set_getD _ _ _ _ _ (by rw [hcl1, hi8, hi4]; omega)]
      by_cases hk1 : k = i8.val
      · have e1 : prefixOf (Block376.ofArray bytes) (2 * iter.start.val + 1) =
            (Block376.ofArray bytes).prefixGroup iter.start.val / 2 ^ 20 := by
          rw [prefixOf, if_neg (show ¬ ((2 * iter.start.val + 1) % 2 = 0) by omega),
            show (2 * iter.start.val + 1) / 2 = iter.start.val by omega]
        rw [if_pos hk1, hw1, hhi, hP, hk1, hi8, hi4, e1]
      · rw [if_neg hk1, hcs1, array_set_getD _ _ _ _ _ (by rw [hcl, hi4]; omega)]
        by_cases hk0 : k = i4.val
        · have e0 : prefixOf (Block376.ofArray bytes) (2 * iter.start.val) =
              (Block376.ofArray bytes).prefixGroup iter.start.val % 2 ^ 20 := by
            rw [prefixOf, if_pos (show (2 * iter.start.val) % 2 = 0 by omega),
              show 2 * iter.start.val / 2 = iter.start.val by omega]
          rw [if_pos hk0, hw0, hlo, hP, hk0, hi4, e0]
        · rw [if_neg hk0]
          rw [hi8, hi4] at hk1
          rw [hi4] at hk0
          exact hinv k (by omega)
    · have hlt' : ¬ iter.start.val < iter.end.val := by rw [hend, he]; exact hlt
      simp only [hlt', ite_false] at x_post
      obtain ⟨rfl, hst'⟩ := x_post
      try simp only [WP.spec_ok]
      intro j hj
      have : iter.start.val = 64 := by omega
      exact hinv j (by rw [this]; exact hj)
  · refine ⟨rfl, by simp, ?_⟩
    intro k hk
    simp at hk

/-- `direct_group::decode_block`: the layout of the degree `logn`. -/
theorem decode_block_triple (bytes : Std.Array Std.U8 376#usize) (logn : Std.Usize)
    (cells : Std.Array Std.U32 128#usize) (hlogn : logn.val = 9 ∨ logn.val = 10) :
    direct_group.decode_block bytes logn cells ⦃ r =>
      CellsDecoded (FalconQ64.Spec.Storage.degreeOf logn.val) bytes r ⦄ := by
  unfold direct_group.decode_block
  have hst : (if logn = 10#usize then ok direct_group.STARTS_1024 else ok direct_group.STARTS_512 :
      Result (Std.Array Std.U32 36#usize)) =
      ok (startsArray (FalconQ64.Spec.Storage.degreeOf logn.val)) := by
    rcases hlogn with h | h
    · have : logn ≠ 10#usize := by intro e; rw [e] at h; simp at h
      rw [if_neg this]; simp [startsArray, FalconQ64.Spec.Storage.degreeOf, h]
    · have : logn = 10#usize := by scalar_tac
      rw [if_pos this]; simp [startsArray, FalconQ64.Spec.Storage.degreeOf, h]
  rw [hst, bind_ok]
  have hbd : direct_group.BLOCK_DRAWS = 128#usize := by unfold direct_group.BLOCK_DRAWS; rfl
  rw [hbd]
  step as ⟨i, hi⟩
  exact decode_block_loop_spec _ bytes cells i (by rw [hi])

/-! ### `endpoint` -/

/-- No overflow of `q0 + high_product(square, q2 + high_product(square, q4))` in `endpoint`. -/
theorem poly_lt (f q2' : ℕ) (hf : f < 2 ^ 64) (hq : q2' ≤ 4327705222860119) :
    highProduct (highProduct f f) q2' ≤ highProduct f 399572145162490215 :=
  highProduct_mono (highProduct_le_left f f hf) (by omega)

/-- `direct_group::endpoint` = `Spec.DirectGroup.endpoint`, for all
inputs. -/
theorem endpoint_spec (distance ss scale : Std.U64) :
    direct_group.endpoint distance ss scale ⦃ r =>
      r.1.val = (endpoint distance.val ss.val scale.val).1 ∧
      r.2.val = (endpoint distance.val ss.val scale.val).2 ⦄ := by
  unfold direct_group.endpoint
  step with high_product_spec as ⟨i, hi⟩
  step with high_product_spec as ⟨y, hy⟩
  step as ⟨i1, hi1, _⟩
  step with lift_spec as ⟨power, hpw⟩
  step as ⟨fraction, hfr, _⟩
  have hsz : U64.size = 2 ^ 64 := by norm_num [U64.size, U64.numBits]
  have hfl : fraction.val < 2 ^ 64 := by scalar_tac
  step with high_product_spec as ⟨i2, hi2⟩
  have h2 := highProduct_lt_right fraction.val 399572145162490215 hfl
  step as ⟨q0, hq0⟩
  step with high_product_spec as ⟨i3, hi3⟩
  have h3 := highProduct_lt_right fraction.val 31246030782652 hfl
  step as ⟨q2, hq2⟩
  step with high_product_spec as ⟨i4, hi4⟩
  have h4 := highProduct_lt_right fraction.val 725120990 hfl
  step as ⟨q4, hq4⟩
  step with high_product_spec as ⟨sq, hsq⟩
  step with high_product_spec as ⟨i5, hi5⟩
  have h5 : i5.val ≤ q4.val := by rw [hi5]; exact highProduct_lt_right _ _ (by scalar_tac)
  step as ⟨i6, hi6⟩
  step with high_product_spec as ⟨i7, hi7⟩
  have h7 : i7.val ≤ i2.val := by
    rw [hi7, hi2, hsq]; exact poly_lt fraction.val i6.val hfl (by omega)
  step as ⟨weight, hweight⟩
  step with high_product_spec as ⟨w1, hw1⟩
  step with high_product_spec as ⟨w2, hw2⟩
  step with high_product_spec as ⟨w3, hw3⟩
  step with high_product_spec as ⟨w4, hw4⟩
  step with high_product_spec as ⟨w5, hw5⟩
  step with high_product_spec as ⟨mass, hmass⟩
  have hpow : power.val = y.val / 2 ^ 52 := by
    rw [hpw, UScalar.cast_val_eq, hi1, Nat.shiftRight_eq_div_pow]
    apply Nat.mod_eq_of_lt
    rw [Nat.div_lt_iff_lt_mul (by norm_num)]; simp only [UScalarTy.U32_numBits_eq]; scalar_tac
  have hpl : power.val < 4096 := by
    rw [hpow, Nat.div_lt_iff_lt_mul (by norm_num)]; scalar_tac
  step as ⟨i8, hi8⟩
  step with lift_spec as ⟨i9, hi9⟩
  step with mask_spec as ⟨i10, hi10⟩
  step with lift_spec as ⟨hiw, hhiw⟩
  step with lift_spec as ⟨i11, hi11⟩
  step with lift_spec as ⟨i12, hi12⟩
  step with lift_spec as ⟨i13, hi13⟩
  step with lift_spec as ⟨i14, hi14⟩
  step with select_spec as ⟨lo, hlo⟩
  step with mask_spec as ⟨i15, hi15⟩
  step with lift_spec as ⟨i16, hi16⟩
  try simp only [WP.spec_ok]
  have hY : y.val = highProduct (highProduct distance.val distance.val) ss.val := by rw [hy, hi]
  have hF : fraction.val = y.val * 2 ^ 12 % 2 ^ 64 := by
    rw [hfr, Nat.shiftLeft_eq, hsz]
  have hW : weight.val = 18446744073709550324 - highProduct fraction.val 399572145162490215 +
      highProduct (highProduct fraction.val fraction.val)
        (4327536027821671 - highProduct fraction.val 31246030782652 +
          highProduct (highProduct fraction.val fraction.val)
            (169195038448 - highProduct fraction.val 725120990)) := by
    rw [hweight, hq0, hi7, hi6, hq2, hi5, hq4, hsq, hi2, hi3, hi4]
  have hM : mass.val = highProduct scale.val (squareFive weight.val) := by
    rw [hmass, hw5, hw4, hw3, hw2, hw1]; rfl
  simp only [endpoint]
  rw [← hY, ← hF, ← hW, ← hM, ← hpow]
  have e20 : decide (power < 20#u32) = decide (power.val < 20) := by
    simp only [decide_eq_decide]; scalar_tac
  have e84 : decide (power < 84#u32) = decide (power.val < 84) := by
    simp only [decide_eq_decide]; scalar_tac
  constructor
  · rw [hhiw, hi10, e20, hi9]
    by_cases h20 : power.val < 20
    · simp only [h20, decide_true, ite_true, and_max_val, wshr_val, hi8]
      rw [Nat.mod_eq_of_lt (by omega)]
    · simp only [h20, decide_false, ite_false, Bool.false_eq_true, and_zero_val]
  · rw [hi16, hi15, hlo, e20, e84, hi12, hi14, hi11, hi13]
    by_cases h20 : power.val < 20
    · have h84 : power.val < 84 := by omega
      simp only [h20, h84, decide_true, ite_true, and_max_val, wshl_val, wsub32_val]
      have e : ((20#u32 : Std.U32).val + (2 ^ 32 - power.val)) % 2 ^ 32 % 64 = 20 - power.val := by
        have : (20#u32 : Std.U32).val + (2 ^ 32 - power.val) = (20 - power.val) + 2 ^ 32 := by
          have h20' : (20#u32 : Std.U32).val = 20 := rfl
          omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [e]
    · by_cases h84 : power.val < 84
      · simp only [h20, h84, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
          and_max_val, wshr_val, wsub32_val]
        have e : (power.val + (2 ^ 32 - (20#u32 : Std.U32).val)) % 2 ^ 32 % 64 = power.val - 20 := by
          have : power.val + (2 ^ 32 - (20#u32 : Std.U32).val) = (power.val - 20) + 2 ^ 32 := by
            have h20' : (20#u32 : Std.U32).val = 20 := rfl
            omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [e]
        symm; apply Nat.mod_eq_of_lt
        have : mass.val < 2 ^ 64 := by scalar_tac
        exact lt_of_le_of_lt (Nat.div_le_self _ _) this
      · simp only [h20, h84, decide_false, ite_false, Bool.false_eq_true, and_zero_val]

/-! ### `reserve` -/

/-- The loop of `direct_group::reserve`. -/
theorem reserve_loop_spec (bytes : Std.Array Std.U8 376#usize) (used : Std.U32) :
    direct_group.reserve_loop { start := 0#usize, «end» := 7#usize } bytes used core.num.U64.MAX
      ⦃ v => v.val = if used.val < 7 then (Block376.ofArray bytes).suffixWord used.val
        else 2 ^ 64 - 1 ⦄ := by
  unfold direct_group.reserve_loop
  apply loop.spec_decr_nat (fun x => 7 - x.1.start.val)
    (fun x => x.1.end = 7#usize ∧ x.1.start.val ≤ 7 ∧ x.2.val =
      if used.val < x.1.start.val then (Block376.ofArray bytes).suffixWord used.val else 2 ^ 64 - 1)
  · rintro ⟨iter, value⟩ ⟨hend, hst, hv⟩
    simp only at hend hst hv
    unfold direct_group.reserve_loop.body
    step as ⟨x, iter', x_post, hend'⟩
    by_cases hlt : iter.start.val < 7
    · have hlt' : iter.start.val < iter.end.val := by rw [hend]; simpa using hlt
      simp only [hlt', ite_true] at x_post
      obtain ⟨rfl, hst'⟩ := x_post
      have hpb : direct_group.PREFIX_BYTES = 320#usize := by unfold direct_group.PREFIX_BYTES; rfl
      simp only [direct_group.select, core.hint.select_unpredictable, lift, bind_ok, hpb,
        Array.to_slice_mut]
      step*
      refine ⟨by rw [hend', hend], by omega, ?_, by omega⟩
      have hc : (UScalar.cast UScalarTy.U32 iter.start).val = iter.start.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by norm_num; omega)
      have ed : decide (used = UScalar.cast UScalarTy.U32 iter.start) =
          decide (used.val = iter.start.val) := by
        simp only [decide_eq_decide, ← hc]
        exact ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩
      rw [ed, hst']
      by_cases heq : used.val = iter.start.val
      · have hlt2 : used.val < iter.start.val + 1 := by omega
        simp only [heq, decide_true, ite_true, Nat.lt_add_one]
        rw [from_le_bytes_val8, Array.from_slice_val _ _ (by rw [s2_post, s1_post, Array.val_to_slice, i2_post]; simp [List.slice]; omega),
          s2_post, s1_post, Array.val_to_slice, i2_post, slice_map _ _ _ (by omega)]
        simp only [Block376.suffixWord, Block376.le, prefixBytes, start_post, i1_post]
      · have hlt2 : (used.val < iter.start.val + 1) ↔ used.val < iter.start.val := by omega
        simp only [heq, decide_false, Bool.false_eq_true, ite_false, hlt2]
        exact hv
    · have hlt' : ¬ iter.start.val < iter.end.val := by rw [hend]; simpa using hlt
      simp only [hlt', ite_false] at x_post
      obtain ⟨rfl, hst'⟩ := x_post
      try simp only [WP.spec_ok]
      rw [hv]
      have : iter.start.val = 7 := by omega
      rw [this]
  · refine ⟨rfl, by simp, ?_⟩
    have : ¬ used.val < (0#usize : Std.Usize).val := by simp
    rw [ite_eq_right_iff.2 (fun h => absurd h this)]; rfl

/-- `direct_group::reserve` = `Spec.DirectGroup.reserve`. -/
theorem reserve_spec (bytes : Std.Array Std.U8 376#usize) (used : Std.U32) :
    direct_group.reserve bytes used ⦃ r => r.val = reserve (Block376.ofArray bytes) used.val ⦄ := by
  unfold direct_group.reserve
  obtain ⟨v, hv, hvv⟩ := FalconQ64.Refine.exists_ok_of_spec (reserve_loop_spec bytes used)
  rw [hv]; try simp only [WP.spec_ok]; rw [hvv]; rfl

/-! ### `draw_one` -/

/-- `oneCore` evaluated through its intermediate values. -/
theorem oneCore_of (deg : FalconQ64.Spec.Degree) (center «prefix» ss sc suffix flip d index radius near
    delta distance hi lo rel : ℕ) (hF : flip = center / 2 ^ 63)
    (hD : d = if flip ≠ 0 then (2 ^ 64 - center) % 2 ^ 64 else center)
    (hI : index = cellIndex deg «prefix») (hR : radius = 18 - index / 2) (hN : near = index % 2)
    (hDe : delta = d / 2 ^ 6)
    (hDi : distance = (radius * 2 ^ 58 + (if near ≠ 0 then (2 ^ 64 - delta) % 2 ^ 64 else delta)) % 2 ^ 64)
    (hH : hi = (endpoint distance ss sc).1) (hL : lo = (endpoint distance ss sc).2)
    (hRel : rel = cellRow deg «prefix») :
    oneCore deg center «prefix» ss sc suffix =
      ((flip : ℤ) + (1 - 2 * ((flip ^^^ (1 - near) : ℕ) : ℤ)) *
        ((if (decide (rel < hi) || (decide (rel = hi) && decide (suffix < lo))) then radius else 0 : ℕ) : ℤ),
       decide (rel = hi)) := by
  subst hF hD hI hR hN hDe hDi hH hL hRel
  rfl

/-- The distance of `draw_one`: `|offset · 2^58 - d/2^6|` with the signed offset byte of
interval `j` equals the specification's `radius · 2^58 ∓ delta`. -/
theorem distance_eq (j delta : ℕ) (hj : j < 36) (hd : delta ≤ 2 ^ 57) :
    (if (offsetByte j * 2 ^ 58 % 2 ^ 64 + (2 ^ 64 - delta)) % 2 ^ 64 / 2 ^ 63 ≠ 0 then
        (2 ^ 64 - (offsetByte j * 2 ^ 58 % 2 ^ 64 + (2 ^ 64 - delta)) % 2 ^ 64) % 2 ^ 64
      else (offsetByte j * 2 ^ 58 % 2 ^ 64 + (2 ^ 64 - delta)) % 2 ^ 64) =
      ((18 - j / 2) * 2 ^ 58 + (if j % 2 ≠ 0 then (2 ^ 64 - delta) % 2 ^ 64 else delta)) % 2 ^ 64 := by
  unfold offsetByte
  have e58 : (2 : ℕ) ^ 58 = 288230376151711744 := by norm_num
  have e57 : (2 : ℕ) ^ 57 = 144115188075855872 := by norm_num
  have e63 : (2 : ℕ) ^ 63 = 9223372036854775808 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  rw [e57] at hd
  rw [e58, e63, e64]
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · rw [if_neg (show ¬ (j % 2 = 1) by omega), if_neg (show ¬ (j % 2 ≠ 0) by omega)]
    have hr1 : 1 ≤ 18 - j / 2 := by omega
    have hr2 : 18 - j / 2 ≤ 18 := by omega
    generalize 18 - j / 2 = r at hr1 hr2 ⊢
    split_ifs <;> omega
  · rw [if_pos (show j % 2 = 1 from h), if_pos (show j % 2 ≠ 0 by omega)]
    have hr1 : 1 ≤ 18 - j / 2 := by omega
    have hr2 : 18 - j / 2 ≤ 18 := by omega
    generalize 18 - j / 2 = r at hr1 hr2 ⊢
    split_ifs <;> omega

theorem offsetByte_xor (j : ℕ) (hj : j < 36) :
    offsetByte j ^^^ 128 = if j % 2 = 1 then 128 + (18 - j / 2) else 128 - (18 - j / 2) := by
  have key : ∀ j < 36, offsetByte j ^^^ 128 =
      if j % 2 = 1 then 128 + (18 - j / 2) else 128 - (18 - j / 2) := by decide
  exact key j hj

/-- `direct_group::draw_one` on the descriptor of a prefix =
`Spec.DirectGroup.one`. -/
theorem draw_one_triple (deg : FalconQ64.Spec.Degree) (center : Std.U64) (cell : Std.U32)
    (ss scale : Std.U64) (bytes : Std.Array Std.U8 376#usize) (used : Std.U32) («prefix» : ℕ)
    (hp : «prefix» < 2 ^ 20) (hcell : cell.val = descriptorWord deg «prefix»)
    (hu : used.val + 1 < 2 ^ 32) :
    direct_group.draw_one center cell ss scale bytes used ⦃ r =>
      r.1.val = (one deg center.val «prefix» ss.val scale.val (Block376.ofArray bytes) used.val).1 ∧
      r.2.val = (one deg center.val «prefix» ss.val scale.val (Block376.ofArray bytes) used.val).2 ⦄ := by
  obtain ⟨hj36, hlo36, hhi36⟩ := Cert.DirectDecoder.cellIndex_spec deg _ hp
  have hrow : cellRow deg «prefix» < 2 ^ 20 := by unfold cellRow; omega
  have hob := FalconQ64.Spec.DirectSigner.offsetByte_lt _ hj36
  have hcellhi : cell.val / 2 ^ 24 = offsetByte (cellIndex deg «prefix») := by
    rw [hcell, descriptorWord]; omega
  have hcelllo : cell.val % 2 ^ 20 = cellRow deg «prefix» := by
    rw [hcell, descriptorWord]; omega
  have hsz : U64.size = 2 ^ 64 := by norm_num [U64.size, U64.numBits]
  unfold direct_group.draw_one
  step as ⟨flip, hflip, _⟩
  have hF : flip.val = center.val / 2 ^ 63 := by rw [hflip, Nat.shiftRight_eq_div_pow]
  have hcl : center.val < 2 ^ 64 := by scalar_tac
  have hF1 : flip.val ≤ 1 := by rw [hF]; omega
  step with lift_spec as ⟨i, hi⟩
  step with lift_spec as ⟨ix, hix⟩
  step with lift_spec as ⟨d, hd⟩
  have hD : d.val = if flip.val ≠ 0 then (2 ^ 64 - center.val) % 2 ^ 64 else center.val := by
    rw [hd, hix, hi]; exact mask_abs_val center flip hF1
  have hdl : d.val ≤ 2 ^ 63 := by rw [hD, hF]; split_ifs <;> omega
  step as ⟨i1, hi1, _⟩
  have hi1v : i1.val = offsetByte (cellIndex deg «prefix») := by
    rw [hi1, Nat.shiftRight_eq_div_pow, hcellhi]
  step with lift_spec as ⟨i2, hi2⟩
  have hi2v : i2.val = offsetByte (cellIndex deg «prefix») := by rw [hi2, fromU64U32_val, hi1v]
  step as ⟨i3, hi3, _⟩
  have hi3v : i3.val = offsetByte (cellIndex deg «prefix») * 2 ^ 58 % 2 ^ 64 := by
    rw [hi3, Nat.shiftLeft_eq, hsz, hi2v]
  step as ⟨i4, hi4, _⟩
  have hi4v : i4.val = d.val / 2 ^ 6 := by rw [hi4, Nat.shiftRight_eq_div_pow]
  step with lift_spec as ⟨signed, hsg⟩
  have hsgv : signed.val = (offsetByte (cellIndex deg «prefix») * 2 ^ 58 % 2 ^ 64 +
      (2 ^ 64 - d.val / 2 ^ 6)) % 2 ^ 64 := by
    rw [hsg, core.num.U64.wrapping_sub_val_eq, hi3v, hi4v]
    have : UScalar.size UScalarTy.U64 = 2 ^ 64 := by norm_num [U64.size, U64.numBits]
    rw [this]
  step as ⟨i5, hi5, _⟩
  have hi5v : i5.val = signed.val / 2 ^ 63 := by rw [hi5, Nat.shiftRight_eq_div_pow]
  have hi5l : i5.val ≤ 1 := by
    have : signed.val < 2 ^ 64 := by scalar_tac
    rw [hi5v]; omega
  step with lift_spec as ⟨neg, hneg⟩
  step with lift_spec as ⟨i6, hi6⟩
  step with lift_spec as ⟨distance, hdist⟩
  have hdistv : distance.val = ((18 - cellIndex deg «prefix» / 2) * 2 ^ 58 +
      (if cellIndex deg «prefix» % 2 ≠ 0 then (2 ^ 64 - d.val / 2 ^ 6) % 2 ^ 64 else d.val / 2 ^ 6)) %
        2 ^ 64 := by
    rw [← distance_eq _ _ hj36 (by omega), ← hsgv, hdist, hi6, hneg,
      mask_abs_sub_val signed i5 hi5l, hi5v]
  step with endpoint_spec as ⟨hiw, low, hhiw, hlow⟩
  step with lift_spec as ⟨i7, hi7⟩
  step with lift_spec as ⟨rel, hrel⟩
  have hrelv : rel.val = cellRow deg «prefix» := by
    rw [hrel, fromU64U32_val, hi7, UScalar.val_and]
    have : (1048575#u32 : Std.U32).val = 2 ^ 20 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod, hcelllo]
  step with reserve_spec as ⟨suffix, hsuf⟩
  step with lift_spec as ⟨i8, hi8⟩
  step with lift_spec as ⟨used1, hused1⟩
  step with uses_neighbor_spec as ⟨take, htake⟩
  step with lift_spec as ⟨i9, hi9⟩
  have hi9v : i9.val = offsetByte (cellIndex deg «prefix») ^^^ 128 := by
    rw [hi9, UScalar.val_xor, hi1v]; rfl
  have hx := offsetByte_xor _ hj36
  step with lift_spec as ⟨i10, hi10⟩
  have hi10v : i10.val = ((offsetByte (cellIndex deg «prefix») ^^^ 128 : ℕ) : ℤ) := by
    rw [hi10, u32_hcast_small _ (by rw [hi9v, hx]; split_ifs <;> omega), hi9v]
  have hi10b : 110 ≤ i10.val ∧ i10.val ≤ 146 := by
    rw [hi10v, hx]; split_ifs <;> omega
  step as ⟨offset, hoff⟩
  have hoffv : offset.val = if cellIndex deg «prefix» % 2 = 1 then ((18 - cellIndex deg «prefix» / 2 : ℕ) : ℤ)
      else -((18 - cellIndex deg «prefix» / 2 : ℕ) : ℤ) := by
    rw [hoff, hi10v, hx]; split_ifs <;> omega
  have hoffb : -18 ≤ offset.val ∧ offset.val ≤ 18 := by rw [hoffv]; split_ifs <;> omega
  step with lift_spec as ⟨i11, hi11⟩
  have hi11v : i11.val = if take then 1 else 0 := by rw [hi11, fromI32Bool_val]
  have hi11b : 0 ≤ i11.val ∧ i11.val ≤ 1 := by rw [hi11v]; split_ifs <;> omega
  step as ⟨i12, hi12⟩
  have hi12m : i12.val = 0 ∨ i12.val = -1 := by rw [hi12, hi11v]; split_ifs <;> simp
  step with lift_spec as ⟨chosen, hch⟩
  have hchv : chosen.val = if take then offset.val else 0 := by
    rw [hch, i32_and_val _ _ hi12m, hi12, hi11v]; cases take <;> simp
  have hchb : -18 ≤ chosen.val ∧ chosen.val ≤ 18 := by rw [hchv]; split_ifs <;> omega
  step with lift_spec as ⟨f, hf⟩
  have hfv : f.val = (flip.val : ℤ) := by rw [hf, u64_hcast_small _ (by omega)]
  have hfb : 0 ≤ f.val ∧ f.val ≤ 1 := by rw [hfv]; omega
  step as ⟨i13, hi13⟩
  have hi13m : i13.val = 0 ∨ i13.val = -1 := by rw [hi13, hfv]; omega
  step with lift_spec as ⟨i14, hi14⟩
  have hi14v : i14.val = if flip.val = 0 then chosen.val else -chosen.val - 1 := by
    rw [hi14, i32_xor_val _ _ hi13m, hi13, hfv]
    by_cases h0 : flip.val = 0
    · simp [h0]
    · simp [h0] <;> omega
  have hi14b : -19 ≤ i14.val ∧ i14.val ≤ 18 := by rw [hi14v]; split_ifs <;> omega
  step as ⟨i15, hi15⟩
  step as ⟨i16, hi16⟩
  try simp only [WP.spec_ok]
  -- the specification side
  have key := oneCore_of deg center.val «prefix» ss.val scale.val (reserve (Block376.ofArray bytes) used.val)
    flip.val d.val (cellIndex deg «prefix») (18 - cellIndex deg «prefix» / 2) (cellIndex deg «prefix» % 2)
    (d.val / 2 ^ 6) distance.val hiw.val low.val rel.val hF (by rw [hD, hF]) rfl rfl rfl rfl
    hdistv hhiw hlow hrelv
  have elt : decide (rel < hiw) = decide (rel.val < hiw.val) := decide_eq_decide.2 (UScalar.lt_equiv _ _)
  have eeq : decide (rel = hiw) = decide (rel.val = hiw.val) :=
    decide_eq_decide.2 ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩
  have elt2 : decide (suffix < low) = decide (suffix.val < low.val) :=
    decide_eq_decide.2 (UScalar.lt_equiv _ _)
  have htk : take = (decide (rel.val < hiw.val) || (decide (rel.val = hiw.val) &&
      decide (reserve (Block376.ofArray bytes) used.val < low.val))) := by
    rw [htake, elt, eeq, elt2, hsuf]
  simp only [one]
  rw [key, ← htk]
  constructor
  · rw [hi16, hi15, hi14v, hchv, hoffv, hfv]
    have hxor : ∀ a b : ℕ, a ≤ 1 → b ≤ 1 → ((a ^^^ b : ℕ) : ℤ) = if a = b then 0 else 1 := by
      intro a b ha hb
      interval_cases a <;> interval_cases b <;> rfl
    rw [hxor _ _ hF1 (by omega)]
    rcases Nat.mod_two_eq_zero_or_one (cellIndex deg «prefix») with hn | hn <;>
      rcases (show flip.val = 0 ∨ flip.val = 1 by omega) with h0 | h0 <;>
      cases take <;> simp [hn, h0] <;> omega
  · rw [hused1, core.num.U32.wrapping_add_val_eq, hi8, fromU32Bool_val, eeq]
    have hs32 : UScalar.size UScalarTy.U32 = 2 ^ 32 := by norm_num [U32.size, U32.numBits]
    rw [hs32]
    split_ifs <;> omega

/-! ### `draw_pair` -/

/-- `direct_group::draw_pair` with decoded cells =
`Spec.DirectGroup.pair`. -/
theorem draw_pair_triple (deg : FalconQ64.Spec.Degree) (width : Std.U64)
    (centers : Std.Array Std.U64 2#usize) (slot : Std.Usize) (bytes : Std.Array Std.U8 376#usize)
    (cells : Std.Array Std.U32 128#usize) (used : Std.U32) (hcells : CellsDecoded deg bytes cells)
    (hu : used.val + 2 < 2 ^ 32) :
    direct_group.draw_pair width centers slot bytes cells used ⦃ r =>
      (r.1.val.getD 0 0#i32).val = (pair deg width.val (centers.val.getD 0 0#u64).val
        (centers.val.getD 1 0#u64).val slot.val (Block376.ofArray bytes) used.val).1.1 ∧
      (r.1.val.getD 1 0#i32).val = (pair deg width.val (centers.val.getD 0 0#u64).val
        (centers.val.getD 1 0#u64).val slot.val (Block376.ofArray bytes) used.val).1.2 ∧
      r.2.val = (pair deg width.val (centers.val.getD 0 0#u64).val
        (centers.val.getD 1 0#u64).val slot.val (Block376.ofArray bytes) used.val).2 ⦄ := by
  unfold direct_group.draw_pair
  step with lift_spec as ⟨i, hi⟩
  have hiv : i.val = slot.val % 64 := by
    rw [hi, UScalar.val_and]
    have : (63#usize : Std.Usize).val = 2 ^ 6 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  step as ⟨at0, hat0⟩
  step with high_product_spec as ⟨i1, hi1⟩
  step with high_product_spec as ⟨ss, hss⟩
  step with high_product_spec as ⟨sc, hsc⟩
  have hcl : cells.val.length = 128 := by simp
  step as ⟨c0, hc0⟩
  step as ⟨cl0, hcl0⟩
  have hidx0 : at0.val = 2 * (slot.val % 64) := by rw [hat0, hiv]; ring
  have hcl0v : cl0.val = descriptorWord deg (prefixOf (Block376.ofArray bytes) (2 * (slot.val % 64))) := by
    rw [hcl0, ← List.getD_eq_getElem cells.val 0#u32 (by omega), hidx0]
    exact hcells _ (by unfold positions; omega)
  step with draw_one_triple deg c0 cl0 ss sc bytes used _ (prefixOf_lt _ _) hcl0v (by omega)
    as ⟨first, used1, hf1, hu1⟩
  have hu1' : used1.val ≤ used.val + 1 := by rw [hu1]; exact (one_used _ _ _ _ _ _ _).2
  step as ⟨c1, hc1⟩
  step as ⟨i5, hi5⟩
  step as ⟨cl1, hcl1⟩
  have hcl1v : cl1.val = descriptorWord deg (prefixOf (Block376.ofArray bytes) (2 * (slot.val % 64) + 1)) := by
    have hidx1 : i5.val = 2 * (slot.val % 64) + 1 := by rw [hi5, hidx0]
    rw [hcl1, ← List.getD_eq_getElem cells.val 0#u32 (by omega), hidx1]
    exact hcells _ (by unfold positions; omega)
  step with draw_one_triple deg c1 cl1 ss sc bytes used1 _ (prefixOf_lt _ _) hcl1v (by omega)
    as ⟨second, used2, hs1, hu2⟩
  try simp only [WP.spec_ok]
  have hc0' : centers.val.getD 0 0#u64 = c0 := by rw [hc0, List.getD_eq_getElem _ _ (by simp)]
  have hc1' : centers.val.getD 1 0#u64 = c1 := by rw [hc1, List.getD_eq_getElem _ _ (by simp)]
  rw [hc0', hc1']
  dsimp only [pair, scaledSquareOf, scaleOf, squareConst, scaleConst]
  rw [← hi1, ← hss, ← hsc, ← hu1, ← hf1, ← hs1, ← hu2]
  simp [Array.make]

/-! ### `LeafGroup::draw` -/

/-- `LeafGroup::draw` (`signing/mod.rs`) = `Spec.DirectGroup.groupDraw`: at slot 0 it reads the
next 376 bytes of the pseudorandom stream from the reader into its block (`Shake256Reader::read`) and decodes them; the
group keeps its degree and decoded cells. -/
theorem leafgroup_draw_triple (g : signing.LeafGroup) (width : Std.U64)
    (centers : Std.Array Std.U64 2#usize) (slot : Std.Usize) (rng : shake.Shake256Reader)
    (tape : List ℕ) (hlogn : g.logn.val = 9 ∨ g.logn.val = 10)
    (hS : streamDelivers rng tape) (h0 : slot.val = 0 → blockBytes ≤ tape.length)
    (hn : slot.val ≠ 0 → g.used.val + 2 < 2 ^ 32 ∧
      CellsDecoded (FalconQ64.Spec.Storage.degreeOf g.logn.val) g.bytes g.cells) :
    signing.LeafGroup.draw g width centers slot rng ⦃ r =>
      (r.1.val.getD 0 0#i32).val = (groupDraw (FalconQ64.Spec.Storage.degreeOf g.logn.val)
        (Block376.ofArray g.bytes) g.used.val (Block376.ofList (tape.take blockBytes)) width.val
        (centers.val.getD 0 0#u64).val (centers.val.getD 1 0#u64).val slot.val).1.1 ∧
      (r.1.val.getD 1 0#i32).val = (groupDraw (FalconQ64.Spec.Storage.degreeOf g.logn.val)
        (Block376.ofArray g.bytes) g.used.val (Block376.ofList (tape.take blockBytes)) width.val
        (centers.val.getD 0 0#u64).val (centers.val.getD 1 0#u64).val slot.val).1.2 ∧
      Block376.ofArray r.2.1.bytes = (groupDraw (FalconQ64.Spec.Storage.degreeOf g.logn.val)
        (Block376.ofArray g.bytes) g.used.val (Block376.ofList (tape.take blockBytes)) width.val
        (centers.val.getD 0 0#u64).val (centers.val.getD 1 0#u64).val slot.val).2.1 ∧
      r.2.1.used.val = (groupDraw (FalconQ64.Spec.Storage.degreeOf g.logn.val)
        (Block376.ofArray g.bytes) g.used.val (Block376.ofList (tape.take blockBytes)) width.val
        (centers.val.getD 0 0#u64).val (centers.val.getD 1 0#u64).val slot.val).2.2 ∧
      r.2.1.logn = g.logn ∧
      CellsDecoded (FalconQ64.Spec.Storage.degreeOf g.logn.val) r.2.1.bytes r.2.1.cells ∧
      streamDelivers r.2.2 (if slot.val = 0 then tape.drop blockBytes else tape) ⦄ := by
  unfold signing.LeafGroup.draw
  by_cases hs : slot.val = 0
  · have hs' : slot = 0#usize := by scalar_tac
    have h376 : (Array.to_slice g.bytes).length = blockBytes := by
      simp [Array.to_slice, blockBytes]
    have hlen : (Array.to_slice g.bytes).length ≤ tape.length := by
      rw [h376]; exact h0 hs
    obtain ⟨rng2, s1, hread, hl, hv, hd⟩ :=
      FalconQ64.Spec.DirectSigner.streamDelivers_read hS _ hlen
    rw [h376] at hl hv hd
    simp only [hs', ite_true, lift, bind_ok, Array.to_slice_mut]
    have hr : shake.Shake256Reader.read rng (Array.to_slice g.bytes) ⦃ r => r = (rng2, s1) ⦄ := by
      rw [hread]; simp
    step with hr as ⟨r2, hr2⟩
    subst hr2
    try simp only []
    have hav : (Array.from_slice g.bytes s1).val = s1.val :=
      Array.from_slice_val _ _ (by rw [← Slice.length, hl]; rfl)
    have hb : Block376.ofArray (Array.from_slice g.bytes s1) = Block376.ofList (tape.take blockBytes) := by
      simp only [Block376.ofArray, hav]
      simpa [FalconQ64.Spec.DirectSigner.bytesOf] using congrArg Block376.ofList hv
    step with decode_block_triple (Array.from_slice g.bytes s1) g.logn g.cells hlogn as ⟨cs, hcs⟩
    step with draw_pair_triple _ width centers 0#usize (Array.from_slice g.bytes s1) cs 0#u32 hcs (by simp)
      as ⟨out, u, h1, h2, h3⟩
    try simp only [WP.spec_ok]
    rw [hb] at h1 h2 h3
    have hz : (0#usize : Std.Usize).val = 0 := rfl
    refine ⟨?_, ?_, ?_, ?_, hcs, hd⟩ <;> simp only [groupDraw, hz, ite_true] <;>
      first | exact h1 | exact h2 | exact hb | exact h3
  · have hs' : ¬ slot = 0#usize := by intro e; apply hs; rw [e]; rfl
    simp only [hs', ite_false, bind_ok]
    obtain ⟨hu, hc⟩ := hn hs
    step with draw_pair_triple _ width centers slot g.bytes g.cells g.used hc hu as ⟨out, u, h1, h2, h3⟩
    try simp only [WP.spec_ok]
    refine ⟨?_, ?_, ?_, ?_, hc, by rw [ite_eq_right_iff.mpr (fun h => absurd h hs)]; exact hS⟩ <;> simp only [groupDraw, hs, ite_false] <;>
      first | exact h1 | exact h2 | exact h3 | rfl

/-! ### The statements of `Spec/DirectCode.lean` -/

/-- **`descriptor_spec`**: `direct_group::descriptor` returns the cell
descriptor of every 20-bit prefix, for the layouts of both degrees. -/
theorem descriptor_spec_holds : FalconQ64.Spec.DirectSigner.descriptor_spec := by
  intro deg «prefix» hp
  exact FalconQ64.Refine.exists_ok_of_spec (descriptor_triple deg «prefix» hp)

/-- **`decode_block_spec`**: `direct_group::decode_block` writes the
descriptors of the 128 prefixes of a block. -/
theorem decode_block_spec_holds : FalconQ64.Spec.DirectSigner.decode_block_spec := by
  intro bytes logn cells hlogn
  exact FalconQ64.Refine.exists_ok_of_spec (decode_block_triple bytes logn cells hlogn)

/-- **`draw_one_spec`**: `direct_group::draw_one` returns
the output and the updated counter of `Spec.DirectGroup.one`. -/
theorem draw_one_spec_holds : FalconQ64.Spec.DirectSigner.draw_one_spec := by
  intro deg center cell ss scale bytes used «prefix» hp hc hu
  obtain ⟨⟨z, u⟩, h, h1, h2⟩ :=
    FalconQ64.Refine.exists_ok_of_spec (draw_one_triple deg center cell ss scale bytes used «prefix» hp hc hu)
  exact ⟨z, u, h, h1, h2⟩

/-- **`draw_pair_spec`**: `direct_group::draw_pair` returns the
outputs and the counter of `Spec.DirectGroup.pair`, for every isigma word, center words, slot and block
with its decoded cells. -/
theorem draw_pair_spec_holds : FalconQ64.Spec.DirectSigner.draw_pair_spec := by
  intro deg width centers slot bytes cells used hc hu
  obtain ⟨⟨out, u⟩, h, h1, h2, h3⟩ :=
    FalconQ64.Refine.exists_ok_of_spec (draw_pair_triple deg width centers slot bytes cells used hc hu)
  exact ⟨out, u, h, h1, h2, h3⟩

/-- **`leafgroup_draw_spec`**: `LeafGroup::draw` (`signing/mod.rs`) reads the next 376
bytes of the pseudorandom stream from the reader (`Shake256Reader::read`) and decodes them at slot 0 (resetting the counter) and then
draws the pair (`Spec.DirectGroup.groupDraw`); at other slots it reuses the block and its cells. -/
theorem leafgroup_draw_spec_holds : FalconQ64.Spec.DirectSigner.leafgroup_draw_spec := by
  intro g width centers slot rng tape hlogn hS h0 hn
  obtain ⟨⟨out, g', rng'⟩, h, h1, h2, h3, h4, h5, h6, h7⟩ :=
    FalconQ64.Refine.exists_ok_of_spec (leafgroup_draw_triple g width centers slot rng tape hlogn hS h0 hn)
  exact ⟨out, g', rng', h, h1, h2, h3, h4, h5, h6, h7⟩

end FalconQ64.Refine.DirectGroup
