/-
Arithmetic used by both SamplerZAC implementations. The descriptor and
endpoint proofs take their shift and prefix width from the extracted
constants of each build.
-/
import FalconQ64.Spec.DirectCodeCommon
import FalconQ64.Cert.DecoderLayout
import FalconQ64.Refine.Scalar

open Aeneas Aeneas.Std Result


namespace FalconQ64.Refine.DirectGroup
open falcon_scalar FalconQ64.Spec.DirectGroup
open FalconQ64.Spec.DirectSigner (startsArray offsetByte)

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
  simp only [UScalarTy.U64_numBits_eq] at this ⊢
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
  · rw [h, ite_eq_right (by omega)]
    simp only [Nat.zero_add, Nat.sub_zero, Nat.mod_self, Nat.xor_zero, Nat.add_zero]
    exact Nat.mod_eq_of_lt hx
  · rw [h, ite_eq_left (by omega)]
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
  · rw [h, ite_eq_right (by omega)]
    simp only [Nat.zero_add, Nat.sub_zero, Nat.mod_self, Nat.xor_zero]
    omega
  · rw [h, ite_eq_left (by omega)]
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
    rw [hb, ite_eq_left h]; simp
  · have hb : y.bv = BitVec.allOnes _ := BitVec.eq_of_toInt_eq (by rw [IScalar.bv_toInt_eq, h]; rfl)
    show (x.bv &&& y.bv).toInt = _
    rw [hb, ite_eq_right (by omega), BitVec.and_allOnes]; rfl

/-- `x ^^^ y` for a mask `y ∈ {0, -1}`. -/
theorem i32_xor_val (x y : Std.I32) (hy : y.val = 0 ∨ y.val = -1) :
    (x ^^^ y).val = if y.val = 0 then x.val else -x.val - 1 := by
  rcases hy with h | h
  · have hb : y.bv = 0 := BitVec.eq_of_toInt_eq (by rw [IScalar.bv_toInt_eq, h]; rfl)
    show (x.bv ^^^ y.bv).toInt = _
    rw [hb, ite_eq_left h]; simp
  · have hb : y.bv = BitVec.allOnes _ := BitVec.eq_of_toInt_eq (by rw [IScalar.bv_toInt_eq, h]; rfl)
    show (x.bv ^^^ y.bv).toInt = _
    rw [hb, ite_eq_right (by omega), BitVec.xor_allOnes]
    exact bv_not_toInt x.bv

theorem array_set_getD {α : Type} {N : Std.Usize} (a : Std.Array α N) (i : Std.Usize) (x : α) (k : ℕ)
    (d : α) (hi : i.val < a.length) :
    (a.set i x).val.getD k d = if k = i.val then x else a.val.getD k d := by
  have hi' : i.val < a.val.length := hi
  rw [Std.Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set, List.getD_eq_getElem?_getD]
  by_cases h : k = i.val
  · rw [ite_eq_left h.symm, ite_eq_left hi', ite_eq_left h]; rfl
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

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

theorem starts_small (deg : FalconQ64.Spec.Degree) (j : ℕ) (hj : j ≤ 22) : starts deg j = j :=
  Cert.DirectDecoder.starts_small deg j hj

theorem starts_le (deg : FalconQ64.Spec.Degree) (j : ℕ) (hj : j ≤ 36) : starts deg j ≤ 16384 := by
  have := Cert.DirectDecoder.starts_mono deg hj (le_refl 36)
  rw [Cert.DirectDecoder.starts_last] at this; exact this

/-! ### `descriptor` and `decode_block` -/

/-- Number of intervals reached after checking thresholds `23` through `k - 1`. -/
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
        simp only [ge_iff_le, UScalar.le_equiv, hi1v]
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
      refine ⟨by rw [hend', hend], by omega, by omega, ?_, ?_, by omega⟩
      · rw [hidx1, hidx, hi2v, hst', idxAt_succ deg _ _ hst1]
      · rw [hst1', hstart, hi6v, hst', idxAt_succ deg _ _ hst1]
        by_cases h : starts deg iter.start.val ≤ cell.val
        · rw [ite_eq_left h, ite_eq_left h, idxAt_hit deg _ _ hst1 hlt h,
            show iter.start.val - 1 + 1 = iter.start.val by omega]
          omega
        · rw [ite_eq_right h, ite_eq_right h]; simp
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

/-- Both extracted decoders use a 14-bit cell number and the same offset byte.
The shift is 6 for the shared block and 2 for independent80. -/
theorem descriptorAt_triple (shift : Std.U32) (hs : direct_group.CELL_SHIFT = ok shift)
    (hs6 : shift.val ≤ 6) (deg : FalconQ64.Spec.Degree) («prefix» : Std.U32)
    (hp : «prefix».val / 2 ^ shift.val < 16384) :
    direct_group.descriptor «prefix» (startsArray deg) ⦃ w =>
      let j := Cert.DirectDecoder.cellIdx deg («prefix».val / 2 ^ shift.val)
      w.val = offsetByte j * 2 ^ 24 + («prefix».val - 2 ^ shift.val * starts deg j) ⦄ := by
  unfold direct_group.descriptor
  rw [hs, bind_ok]
  let j := Cert.DirectDecoder.cellIdx deg («prefix».val / 2 ^ shift.val)
  have hj : j < 36 ∧ starts deg j ≤ «prefix».val / 2 ^ shift.val :=
    ⟨(Cert.DirectDecoder.cellIdx_spec deg _ hp).1, (Cert.DirectDecoder.cellIdx_spec deg _ hp).2.1⟩
  have hI36 := hj.1
  have hlo : 2 ^ shift.val * starts deg j ≤ «prefix».val := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).1 hj.2
  have hpow : 2 ^ shift.val ≤ 64 := Nat.pow_le_pow_right (by norm_num : (0 : ℕ) < 2) hs6
  have hpre : «prefix».val < 2 ^ 24 := by
    have h := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos shift.val)).1 hp
    omega
  step as ⟨cell, hcell, _⟩
  have hc : cell.val = «prefix».val / 2 ^ shift.val := by rw [hcell, Nat.shiftRight_eq_div_pow]
  step with select32_spec as ⟨first, hfirst⟩
  have hfv : first.val = min cell.val 22 := by
    rw [hfirst]
    by_cases h : cell.val < 22
    · have : decide (cell < 22#u32) = true := by simp only [decide_eq_true_eq]; scalar_tac
      rw [this, ite_eq_left rfl]; omega
    · have : decide (cell < 22#u32) = false := by simp only [decide_eq_false_iff_not]; scalar_tac
      rw [this]; simp only [Bool.false_eq_true, ite_false]; simp; omega
  step with descriptor_loop_spec deg cell first hfv as ⟨index, start, hidx, hst⟩
  have hI : index.val = j := by rw [hidx, hc]; rfl
  have hS : start.val = starts deg j := by rw [hst, hc]; rfl
  step as ⟨i, hi, _⟩
  have hiv : i.val = j / 2 := by rw [hi, Nat.shiftRight_eq_div_pow, hI]
  have hil : i.val ≤ 17 := by omega
  step as ⟨radius, hrad⟩
  have hradv : radius.val = 18 - j / 2 := by rw [hrad, hiv]
  step as ⟨i1, hi1, _⟩
  have hi1v : i1.val = j % 2 := by
    rw [hi1, UScalar.val_and, hI]; exact Nat.and_one_is_mod _
  step as ⟨i2, hi2⟩
  step with select32_spec as ⟨offset, hoff⟩
  have hoffv : offset.val = offsetByte j := by
    rw [hoff, ne_zero_iff32, hi1v]
    unfold offsetByte
    by_cases h : j % 2 = 1
    · have h' : j % 2 ≠ 0 := by omega
      rw [ite_eq_left h, ite_eq_left (by simpa using h')]
      exact hradv
    · have h' : ¬ j % 2 ≠ 0 := by omega
      rw [ite_eq_right h, ite_eq_right (by simpa using h'), hi2, hradv]
  have hol : offset.val < 256 := by rw [hoffv]; exact FalconQ64.Spec.DirectSigner.offsetByte_lt _ hI36
  step as ⟨i3, hi3, _⟩
  step as ⟨i4, hi4, _⟩
  have hi4v : i4.val = 2 ^ shift.val * starts deg j := by
    rw [hi4, Nat.shiftLeft_eq, hS, Nat.mul_comm (starts deg j)]
    exact Nat.mod_eq_of_lt (by norm_num [U32.size, U32.numBits]; omega)
  step as ⟨i5, hi5⟩
  rw [UScalar.val_or, hi5, hi4v, hi3]
  have hrow : «prefix».val - 2 ^ shift.val * starts deg j < 2 ^ 24 := by omega
  have e3 : offset.val <<< 24 % U32.size = offset.val <<< 24 := by
    apply Nat.mod_eq_of_lt; rw [Nat.shiftLeft_eq]; norm_num [U32.size, U32.numBits]; omega
  rw [e3, ← Nat.shiftLeft_add_eq_or_of_lt hrow, Nat.shiftLeft_eq, hoffv]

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

/-! ### `endpoint` -/

/-- No overflow of `q0 + high_product(square, q2 + high_product(square, q4))` in `endpoint`. -/
theorem poly_lt (f q2' : ℕ) (hf : f < 2 ^ 64) (hq : q2' ≤ 4327705222860119) :
    highProduct (highProduct f f) q2' ≤ highProduct f 399572145162490215 :=
  highProduct_mono (highProduct_le_left f f hf) (by omega)

/-- The masked shifts split the cutoff correctly, including at
`power = bits` and `power = 64 + bits`. -/
theorem split_cutoff_spec (bits : Std.U32) (hb : direct_group.PREFIX_BITS = bits)
    (hb64 : bits.val < 64) (mass : Std.U64) (power : Std.U32) (hpl : power.val < 4096) :
    direct_group.split_cutoff mass power ⦃ r =>
      r.1.val = (splitCutoff bits.val mass.val power.val).1 ∧
      r.2.val = (splitCutoff bits.val mass.val power.val).2 ⦄ := by
  unfold direct_group.split_cutoff
  rw [hb]
  step as ⟨delta, hdelta⟩
  step as ⟨ix, hix⟩
  step with lift_spec as ⟨shifted, hshifted⟩
  step with mask_spec as ⟨highMask, hhighMask⟩
  step with lift_spec as ⟨hiw, hhiw⟩
  step with lift_spec as ⟨sl, hsl⟩
  step with lift_spec as ⟨left, hleft⟩
  step with lift_spec as ⟨sr, hsr⟩
  step with lift_spec as ⟨right, hright⟩
  step with select_spec as ⟨lo, hlo⟩
  step as ⟨limit, hlimit⟩
  step with mask_spec as ⟨lowMask, hlowMask⟩
  step with lift_spec as ⟨low, hlow⟩
  simp only [splitCutoff]
  have eb : decide (power < bits) = decide (power.val < bits.val) :=
    decide_eq_decide.2 (UScalar.lt_equiv _ _)
  have el : decide (power < limit) = decide (power.val < 64 + bits.val) := by
    rw [decide_eq_decide, UScalar.lt_equiv, hlimit]
  constructor
  · rw [hhiw, hhighMask, eb, hshifted]
    by_cases h : power.val < bits.val
    · simp only [h, decide_true, ite_true, and_max_val, wshr_val, hix, hdelta]
      rw [Nat.mod_eq_of_lt (by omega)]
    · simp only [h, decide_false, ite_false, Bool.false_eq_true, and_zero_val]
  · rw [hlow, hlowMask, hlo, eb, el, hleft, hright, hsl, hsr]
    by_cases h : power.val < bits.val
    · have hl : power.val < 64 + bits.val := by omega
      simp only [h, hl, decide_true, ite_true, and_max_val, wshl_val, wsub32_val]
      have e : bits.val + (2 ^ 32 - power.val) = bits.val - power.val + 2 ^ 32 := by omega
      rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (show bits.val - power.val < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show bits.val - power.val < 64 by omega)]
    · by_cases hl : power.val < 64 + bits.val
      · simp only [h, hl, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
          and_max_val, wshr_val, wsub32_val]
        have e : power.val + (2 ^ 32 - bits.val) = power.val - bits.val + 2 ^ 32 := by omega
        rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (show power.val - bits.val < 2 ^ 32 by omega),
          Nat.mod_eq_of_lt (show power.val - bits.val < 64 by omega)]
        symm
        exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by scalar_tac))
      · simp only [h, hl, decide_false, ite_false, Bool.false_eq_true, and_zero_val]

/-- The extracted endpoint agrees with `endpointAt` for every input word. -/
theorem endpointAt_spec (bits : Std.U32) (hb : direct_group.PREFIX_BITS = bits)
    (hb64 : bits.val < 64) (distance ss scale : Std.U64) :
    direct_group.endpoint distance ss scale ⦃ r =>
      r.1.val = (endpointAt bits.val distance.val ss.val scale.val).1 ∧
      r.2.val = (endpointAt bits.val distance.val ss.val scale.val).2 ⦄ := by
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
  simp only [endpointAt, endpointMass]
  rw [← hY, ← hF, ← hW, ← hM, ← hpow]
  exact split_cutoff_spec bits hb hb64 mass power hpl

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
  · rw [ite_eq_right (show ¬ (j % 2 = 1) by omega), ite_eq_right (show ¬ (j % 2 ≠ 0) by omega)]
    have hr1 : 1 ≤ 18 - j / 2 := by omega
    have hr2 : 18 - j / 2 ≤ 18 := by omega
    generalize 18 - j / 2 = r at hr1 hr2 ⊢
    split_ifs <;> omega
  · rw [ite_eq_left (show j % 2 = 1 from h), ite_eq_left (show j % 2 ≠ 0 by omega)]
    have hr1 : 1 ≤ 18 - j / 2 := by omega
    have hr2 : 18 - j / 2 ≤ 18 := by omega
    generalize 18 - j / 2 = r at hr1 hr2 ⊢
    split_ifs <;> omega

theorem offsetByte_xor (j : ℕ) (hj : j < 36) :
    offsetByte j ^^^ 128 = if j % 2 = 1 then 128 + (18 - j / 2) else 128 - (18 - j / 2) := by
  have key : ∀ j < 36, offsetByte j ^^^ 128 =
      if j % 2 = 1 then 128 + (18 - j / 2) else 128 - (18 - j / 2) := by decide
  exact key j hj

end FalconQ64.Refine.DirectGroup
