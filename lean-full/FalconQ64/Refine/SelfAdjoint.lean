/-
The real self-adjoint transform in `preparation/strict_spectrum.rs`.

Each fixed-point word consists of three `u32` limbs in increasing order
of significance. `rxU` reads the unsigned 96-bit value and `rxV` interprets
it as a signed integer.

`selfadj_fft_triple` relates the split, conversion and merge loops to
`Spec.SelfAdjoint.fftSelfAdj`. The merge proofs use `TableReads` for the
public constants. `Refine.Spectrum.selfadj_reads` verifies those reads
against the extracted tables.
-/
import FalconQ64.Generated.Funs
import FalconQ64.Spec.SelfAdjoint
import FalconQ64.Refine.Scalar
import Mathlib.Tactic.LinearCombination

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.SelfAdjoint

open falcon_scalar FalconQ64.Spec FalconQ64.Spec.SelfAdjoint

/-- Limb `k` of an `rx` word. -/
def limb (a : Std.Array Std.U32 3#usize) (k : ℕ) : ℕ := (a.val.getD k 0#u32).val

/-- The unsigned 96-bit value of an `rx` word. -/
def rxU (a : Std.Array Std.U32 3#usize) : ℕ := limb a 0 + limb a 1 * 2 ^ 32 + limb a 2 * 2 ^ 64

theorem limb_lt (a : Std.Array Std.U32 3#usize) (k : ℕ) : limb a k < 2 ^ 32 := by
  unfold limb
  by_cases h : k < a.val.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
    exact (a.val[k]).hBounds
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp

@[simp] theorem limb_make0 (x y z : Std.U32) (h : [x, y, z].length = (3#usize).val) :
    limb (Std.Array.make 3#usize [x, y, z] h) 0 = x.val := by simp [limb, Std.Array.make]

@[simp] theorem limb_make1 (x y z : Std.U32) (h : [x, y, z].length = (3#usize).val) :
    limb (Std.Array.make 3#usize [x, y, z] h) 1 = y.val := by simp [limb, Std.Array.make]

@[simp] theorem limb_make2 (x y z : Std.U32) (h : [x, y, z].length = (3#usize).val) :
    limb (Std.Array.make 3#usize [x, y, z] h) 2 = z.val := by simp [limb, Std.Array.make]

theorem limb_getElem (a : Std.Array Std.U32 3#usize) (k : ℕ) (h : k < a.val.length) :
    limb a k = (a.val[k]).val := by
  unfold limb; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem u32_lt' (x : Std.U32) : x.val < 2 ^ 32 := by
  have := x.hBounds; simpa only [UScalarTy.U32_numBits_eq] using this

theorem u64_lt' (x : Std.U64) : x.val < 2 ^ 64 := by
  have := x.hBounds; simpa only [UScalarTy.U64_numBits_eq] using this

@[simp] theorem fromU64U32_val (x : Std.U32) : (core.convert.num.FromU64U32.from x).val = x.val := by
  unfold core.convert.num.FromU64U32.from
  show (BitVec.setWidth 64 x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (lt_trans (u32_lt' x) (by norm_num))

@[simp] theorem castU32_val (x : Std.U64) : (UScalar.cast UScalarTy.U32 x).val = x.val % 2 ^ 32 := by
  rw [UScalar.cast_val_eq]; simp

@[simp] theorem u32_wadd_val' (x y : Std.U32) :
    (core.num.U32.wrapping_add x y).val = (x.val + y.val) % 2 ^ 32 := by
  rw [core.num.U32.wrapping_add_val_eq]; simp [U32.size, U32.numBits]

@[simp] theorem u32_wsub_val' (x y : Std.U32) :
    (core.num.U32.wrapping_sub x y).val = (x.val + (2 ^ 32 - y.val)) % 2 ^ 32 := by
  rw [core.num.U32.wrapping_sub_val_eq, show UScalar.size UScalarTy.U32 = 2 ^ 32 by simp [U32.size_def, U32.numBits]]

@[simp] theorem u64_wsub_val' (x y : Std.U64) :
    (core.num.U64.wrapping_sub x y).val = (x.val + (2 ^ 64 - y.val)) % 2 ^ 64 := by
  rw [core.num.U64.wrapping_sub_val_eq, show UScalar.size UScalarTy.U64 = 2 ^ 64 by simp [U64.size_def, U64.numBits]]

@[simp] theorem u64_wadd_val' (x y : Std.U64) :
    (core.num.U64.wrapping_add x y).val = (x.val + y.val) % 2 ^ 64 := by
  rw [core.num.U64.wrapping_add_val_eq]; simp [U64.size, U64.numBits]

/-! ### `rx_add`, `rx_sub`: 64-bit low part with `overflowing_add` / `overflowing_sub` -/

theorem ovf_add_eq (x y : Std.U64) :
    core.num.U64.overflowing_add x y = (core.num.U64.wrapping_add x y, decide (2 ^ 64 ≤ x.val + y.val)) := by
  apply Prod.ext
  · rfl
  · show BitVec.uaddOverflow x.bv y.bv = _
    simp only [BitVec.uaddOverflow]
    rfl

theorem ovf_sub_eq (x y : Std.U64) :
    core.num.U64.overflowing_sub x y = (core.num.U64.wrapping_sub x y, decide (x.val < y.val)) := by
  apply Prod.ext
  · rfl
  · show BitVec.usubOverflow x.bv y.bv = _
    simp only [BitVec.usubOverflow]
    rfl

theorem or32 (a0 a1 : ℕ) (h0 : a0 < 2 ^ 32) (h1 : a1 < 2 ^ 32) :
    (a0 ||| a1 * 2 ^ 32 % 2 ^ 64) = a0 + a1 * 2 ^ 32 := by
  rw [Nat.mod_eq_of_lt (by omega), Nat.lor_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt h0,
    Nat.add_comm]

theorem carry_val (x y : ℕ) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (core.convert.num.FromU32Bool.from (decide (2 ^ 64 ≤ x + y))).val = (x + y) / 2 ^ 64 := by
  by_cases h : 2 ^ 64 ≤ x + y
  · rw [decide_eq_true h]; show 1 = _; omega
  · rw [decide_eq_false h]; show 0 = _; omega

theorem borrow_val (x y : ℕ) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (core.convert.num.FromU32Bool.from (decide (x < y))).val = (2 ^ 64 + y - 1 - x) / 2 ^ 64 := by
  by_cases h : x < y
  · rw [decide_eq_true h]; show 1 = _; omega
  · rw [decide_eq_false h]; show 0 = _; omega

theorem rx_add_triple (a b : Std.Array Std.U32 3#usize) :
    preparation.strict_spectrum.rx_add a b ⦃ r => rxU r = (rxU a + rxU b) % 2 ^ 96 ⦄ := by
  unfold preparation.strict_spectrum.rx_add
  simp only [lift, ovf_add_eq]
  step*
  have la0 : limb a 0 = i.val := by rw [i_post, limb_getElem]
  have la1 : limb a 1 = i2.val := by rw [i2_post, limb_getElem]
  have la2 : limb a 2 = i10.val := by rw [i10_post, limb_getElem]
  have lb0 : limb b 0 = i5.val := by rw [i5_post, limb_getElem]
  have lb1 : limb b 1 = i7.val := by rw [i7_post, limb_getElem]
  have lb2 : limb b 2 = i11.val := by rw [i11_post, limb_getElem]
  have := u32_lt' i; have := u32_lt' i2; have := u32_lt' i5; have := u32_lt' i7
  have := u32_lt' i10; have := u32_lt' i11
  have hA : (core.convert.num.FromU64U32.from i ||| i4).val = i.val + i2.val * 2 ^ 32 := by
    rw [UScalar.val_or, fromU64U32_val, i4_post, fromU64U32_val, Nat.shiftLeft_eq]
    simp only [U64.size, U64.numBits]
    exact or32 _ _ (by omega) (by omega)
  have hB : (core.convert.num.FromU64U32.from i5 ||| i9).val = i5.val + i7.val * 2 ^ 32 := by
    rw [UScalar.val_or, fromU64U32_val, i9_post, fromU64U32_val, Nat.shiftLeft_eq]
    simp only [U64.size, U64.numBits]
    exact or32 _ _ (by omega) (by omega)
  simp only [rxU, limb_make0, limb_make1, limb_make2, la0, la1, la2, lb0, lb1, lb2, castU32_val,
    u32_wadd_val', u64_wadd_val', hA, hB]
  rw [carry_val _ _ (by omega) (by omega)]
  simp only [u64_wadd_val', hA, hB, Nat.shiftRight_eq_div_pow] at i15_post
  rw [i15_post]
  omega

set_option maxHeartbeats 4000000 in
theorem rx_sub_triple (a b : Std.Array Std.U32 3#usize) :
    preparation.strict_spectrum.rx_sub a b ⦃ r => rxU r = (rxU a + (2 ^ 96 - rxU b)) % 2 ^ 96 ⦄ := by
  unfold preparation.strict_spectrum.rx_sub
  simp only [lift, ovf_sub_eq]
  step*
  have la0 : limb a 0 = i.val := by rw [i_post, limb_getElem]
  have la1 : limb a 1 = i2.val := by rw [i2_post, limb_getElem]
  have la2 : limb a 2 = i10.val := by rw [i10_post, limb_getElem]
  have lb0 : limb b 0 = i5.val := by rw [i5_post, limb_getElem]
  have lb1 : limb b 1 = i7.val := by rw [i7_post, limb_getElem]
  have lb2 : limb b 2 = i11.val := by rw [i11_post, limb_getElem]
  have := u32_lt' i; have := u32_lt' i2; have := u32_lt' i5; have := u32_lt' i7
  have := u32_lt' i10; have := u32_lt' i11
  have hA : (core.convert.num.FromU64U32.from i ||| i4).val = i.val + i2.val * 2 ^ 32 := by
    rw [UScalar.val_or, fromU64U32_val, i4_post, fromU64U32_val, Nat.shiftLeft_eq]
    simp only [U64.size, U64.numBits]
    exact or32 _ _ (by omega) (by omega)
  have hB : (core.convert.num.FromU64U32.from i5 ||| i9).val = i5.val + i7.val * 2 ^ 32 := by
    rw [UScalar.val_or, fromU64U32_val, i9_post, fromU64U32_val, Nat.shiftLeft_eq]
    simp only [U64.size, U64.numBits]
    exact or32 _ _ (by omega) (by omega)
  simp only [rxU, limb_make0, limb_make1, limb_make2, la0, la1, la2, lb0, lb1, lb2, castU32_val,
    u32_wsub_val', u64_wsub_val', hA, hB]
  rw [borrow_val _ _ (by omega) (by omega)]
  simp only [u64_wsub_val', hA, hB, Nat.shiftRight_eq_div_pow] at i15_post
  rw [i15_post]
  omega

/-- The integer content of the vendor `rx_mul`: with `A = a_h 2^64 + a_l`, `B = b_h 2^64 + b_l`
(`a_h`, `b_h` the signed top limbs), `⌊(A B + 2^63)/2^64⌋ mod 2^96` is
`(t_0 + a_l b_h + a_h b_l) mod 2^96` plus `a_h b_h 2^64`. -/
theorem rxmul64 (a0 a1 a2 b0 b1 b2 : ℕ) (ha0 : a0 < 2 ^ 32) (ha1 : a1 < 2 ^ 32) (ha2 : a2 < 2 ^ 32)
    (hb0 : b0 < 2 ^ 32) (hb1 : b1 < 2 ^ 32) (hb2 : b2 < 2 ^ 32) :
    let al : ℕ := a0 + a1 * 2 ^ 32
    let bl : ℕ := b0 + b1 * 2 ^ 32
    let ah : ℤ := Int.bmod (a2 : ℤ) (2 ^ 32)
    let bh : ℤ := Int.bmod (b2 : ℤ) (2 ^ 32)
    let z : ℕ := ((al * bl + 2 ^ 63) / 2 ^ 64 + ((al : ℤ) * bh % 2 ^ 128).toNat +
      (ah * (bl : ℤ) % 2 ^ 128).toNat) % 2 ^ 128
    z % 2 ^ 32 + z % 2 ^ 64 / 2 ^ 32 % 2 ^ 32 * 2 ^ 32 +
        ((z / 2 ^ 64 % 2 ^ 32 + a2 * b2 % 2 ^ 32) % 2 ^ 32) * 2 ^ 64 =
      asUnsigned 96 ((asSigned 96 (a0 + a1 * 2 ^ 32 + a2 * 2 ^ 64) *
        asSigned 96 (b0 + b1 * 2 ^ 32 + b2 * 2 ^ 64) + 2 ^ 63) / 2 ^ 64) := by
  intro al bl ah bh z
  have ha' : ah = a2 ∨ ah = (a2 : ℤ) - 2 ^ 32 := by
    simp only [ah]; rw [Int.bmod_def]; split_ifs <;> omega
  have hb' : bh = b2 ∨ bh = (b2 : ℤ) - 2 ^ 32 := by
    simp only [bh]; rw [Int.bmod_def]; split_ifs <;> omega
  have hah : asSigned 96 (a0 + a1 * 2 ^ 32 + a2 * 2 ^ 64) = ah * 2 ^ 64 + al := by
    have hs : ah = (if a2 < 2 ^ 31 then (a2 : ℤ) else a2 - 2 ^ 32) := by
      simp only [ah]; rw [Int.bmod_def]; split_ifs <;> omega
    rw [hs]; unfold asSigned; simp only [show 96 - 1 = 95 from rfl, al]
    split_ifs <;> push_cast <;> omega
  have hbh : asSigned 96 (b0 + b1 * 2 ^ 32 + b2 * 2 ^ 64) = bh * 2 ^ 64 + bl := by
    have hs : bh = (if b2 < 2 ^ 31 then (b2 : ℤ) else b2 - 2 ^ 32) := by
      simp only [bh]; rw [Int.bmod_def]; split_ifs <;> omega
    rw [hs]; unfold asSigned; simp only [show 96 - 1 = 95 from rfl, bl]
    split_ifs <;> push_cast <;> omega
  rw [hah, hbh]
  have e : (ah * 2 ^ 64 + (al : ℤ)) * (bh * 2 ^ 64 + (bl : ℤ)) + 2 ^ 63 =
      (((al * bl : ℕ) : ℤ) + 2 ^ 63) + (ah * bh * 2 ^ 64 + (al : ℤ) * bh + ah * (bl : ℤ)) * 2 ^ 64 := by
    push_cast; ring
  rw [e, Int.add_mul_ediv_right _ _ (by norm_num)]
  have hal : al < 2 ^ 64 := by simp only [al]; omega
  have hbl : bl < 2 ^ 64 := by simp only [bl]; omega
  have hahb : -2 ^ 31 ≤ ah ∧ ah < 2 ^ 31 := by simp only [ah]; rw [Int.bmod_def]; split_ifs <;> omega
  have hbhb : -2 ^ 31 ≤ bh ∧ bh < 2 ^ 31 := by simp only [bh]; rw [Int.bmod_def]; split_ifs <;> omega
  have hQ : ∃ k : ℤ, ((a2 * b2 : ℕ) : ℤ) - ah * bh = 2 ^ 32 * k := by
    rcases ha' with h | h <;> rcases hb' with g | g <;> rw [h, g]
    · exact ⟨0, by push_cast; ring⟩
    · exact ⟨a2, by push_cast; ring⟩
    · exact ⟨b2, by push_cast; ring⟩
    · exact ⟨a2 + b2 - 2 ^ 32, by push_cast; ring⟩
  obtain ⟨k, hk⟩ := hQ
  have hP : al * bl < 2 ^ 128 := by
    calc al * bl < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt hal hbl
      _ = 2 ^ 128 := by norm_num
  have h1 : -2 ^ 95 < (al : ℤ) * bh ∧ (al : ℤ) * bh < 2 ^ 95 := by
    have : (0 : ℤ) ≤ al := by positivity
    have : (al : ℤ) < 2 ^ 64 := by exact_mod_cast hal
    constructor <;> nlinarith
  have h2 : -2 ^ 95 < ah * (bl : ℤ) ∧ ah * (bl : ℤ) < 2 ^ 95 := by
    have : (0 : ℤ) ≤ bl := by positivity
    have : (bl : ℤ) < 2 ^ 64 := by exact_mod_cast hbl
    constructor <;> nlinarith
  have h3 : -2 ^ 62 ≤ ah * bh ∧ ah * bh ≤ 2 ^ 62 := by constructor <;> nlinarith
  simp only [z]
  generalize al * bl = P at hP ⊢
  generalize (al : ℤ) * bh = Plh at h1 ⊢
  generalize ah * (bl : ℤ) = Phl at h2 ⊢
  generalize ah * bh = Phh at h3 hk ⊢
  generalize a2 * b2 = Q at hk ⊢
  unfold asUnsigned
  omega

theorem bv_or_add (n : ℕ) (X Y : BitVec n) (k : ℕ) (hx : X.toNat % 2 ^ k = 0) (hy : Y.toNat < 2 ^ k) :
    (X ||| Y).toNat = X.toNat + Y.toNat := by
  rw [BitVec.toNat_or]
  have e : X.toNat = (X.toNat / 2 ^ k) <<< k := by
    rw [Nat.shiftLeft_eq]; have := Nat.div_add_mod X.toNat (2 ^ k); rw [hx] at this; linarith
  rw [e, ← Nat.shiftLeft_add_eq_or_of_lt hy]

theorem bv128_or_add (X Y : BitVec 128) (hx : X.toInt % 2 ^ 64 = 0) (hy0 : 0 ≤ Y.toInt)
    (hy : Y.toInt < 2 ^ 64) : (X ||| Y).toInt = X.toInt + Y.toInt := by
  have hXl := X.isLt
  have hYl := Y.isLt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond X, BitVec.toInt_eq_toNat_cond Y] at *
  have hYn : Y.toNat < 2 ^ 64 := by split_ifs at hy0 hy <;> omega
  have hXn : X.toNat % 2 ^ 64 = 0 := by split_ifs at hx <;> omega
  rw [bv_or_add _ X Y 64 hXn hYn]
  split_ifs <;> omega

/-- `|` of an `i128` word with zero low half and a word below `2^64` is the sum. -/
theorem i128_or_add (x y : Std.I128) (hx : x.val % 2 ^ 64 = 0) (hy0 : 0 ≤ y.val) (hy : y.val < 2 ^ 64) :
    (x ||| y).val = x.val + y.val := by
  obtain ⟨X⟩ := x
  obtain ⟨Y⟩ := y
  exact bv128_or_add X Y hx hy0 hy

theorem bmod_small (x : ℤ) (m : ℕ) (h1 : -(m : ℤ) ≤ 2 * x) (h2 : 2 * x < m) : x.bmod m = x := by
  rw [Int.bmod_def]
  have hm : (0 : ℤ) < m := by omega
  rcases le_or_gt 0 x with h | h
  · have e : x % (m : ℤ) = x := Int.emod_eq_of_lt h (by omega)
    rw [e]; split_ifs <;> omega
  · have h0 : 0 ≤ x + m := by omega
    have hl : x + m < m := by omega
    have e : x % (m : ℤ) = x + m := by
      rw [← Int.add_mul_emod_self_right x 1 (m : ℤ), one_mul, Int.emod_eq_of_lt h0 hl]
    rw [e]; split_ifs <;> omega
theorem bmod32_bounds (a : ℕ) (h : a < 2 ^ 32) :
    -(2 ^ 31 : ℤ) ≤ Int.bmod a 4294967296 ∧ Int.bmod a 4294967296 < 2 ^ 31 := by
  have e : (a : ℤ) % ((4294967296 : ℕ) : ℤ) = a :=
    Int.emod_eq_of_lt (by positivity) (by omega)
  rw [Int.bmod_def, e]
  split_ifs <;> omega

theorem rxword_top (a : ℕ) (h : a < 2 ^ 32) :
    (Int.bmod a 4294967296 * 2 ^ 64).bmod (2 ^ 128) = Int.bmod a 4294967296 * 2 ^ 64 := by
  have := bmod32_bounds a h
  exact bmod_small _ _ (by push_cast; omega) (by push_cast; omega)

theorem rxword_low (a1 a0 : ℕ) (h1 : a1 < 2 ^ 32) (h0 : a0 < 2 ^ 32) :
    ((a1 * 2 ^ 32 + a0 : ℕ) : ℤ).bmod (2 ^ 128) = ((a1 * 2 ^ 32 + a0 : ℕ) : ℤ) :=
  bmod_small _ _ (by push_cast; omega) (by push_cast; omega)

theorem rxword_sum (a0 a1 a2 : ℕ) (h0 : a0 < 2 ^ 32) (h1 : a1 < 2 ^ 32) (h2 : a2 < 2 ^ 32) :
    Int.bmod a2 4294967296 * 2 ^ 64 + ((a1 * 2 ^ 32 + a0 : ℕ) : ℤ) =
      asSigned 96 (a0 + a1 * 2 ^ 32 + a2 * 2 ^ 64) := by
  unfold asSigned
  rw [Int.bmod_def, Int.emod_eq_of_lt (by omega) (by omega)]
  push_cast
  split_ifs <;> omega

theorem rx_word_triple (x : Std.Array Std.U32 3#usize) :
    preparation.strict_spectrum.rx_word x ⦃ r => r.val = asSigned 96 (rxU x) ⦄ := by
  unfold preparation.strict_spectrum.rx_word
  simp only [lift]
  step*
  simp only [I128.Insts.CoreConvertFromU64.from, bind_ok, WP.spec_ok]
  have la0 : limb x 0 = i7.val := by rw [i7_post, limb_getElem]
  have la1 : limb x 1 = i4.val := by rw [i4_post, limb_getElem]
  have la2 : limb x 2 = i.val := by rw [i_post, limb_getElem]
  have h7 := u32_lt' i7
  have h4 := u32_lt' i4
  have h2 := u32_lt' i
  have hs : (core.convert.num.FromI128I32.from (UScalar.hcast IScalarTy.I32 i)).val =
      Int.bmod i.val 4294967296 := by
    rw [core.convert.num.FromI128I32.from_val_eq, UScalar.hcast_val_eq]; rfl
  have h3 : i3.val = Int.bmod i.val 4294967296 * 2 ^ 64 := by
    rw [i3_post, hs, Int.shiftLeft_eq, show I128.size = 2 ^ 128 by simp [I128.size_def, I128.numBits]]
    exact rxword_top _ h2
  have h6 : i6.val = i4.val * 2 ^ 32 := by
    rw [i6_post, fromU64U32_val, Nat.shiftLeft_eq, show U64.size = 2 ^ 64 by simp [U64.size_def, U64.numBits]]
    exact Nat.mod_eq_of_lt (by omega)
  have hlo : (i6 ||| core.convert.num.FromU64U32.from i7).val = i4.val * 2 ^ 32 + i7.val := by
    rw [UScalar.val_or, h6, fromU64U32_val, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt h7]
  have hy : (UScalar.hcast IScalarTy.I128 (i6 ||| core.convert.num.FromU64U32.from i7)).val =
      ((i4.val * 2 ^ 32 + i7.val : ℕ) : ℤ) := by
    rw [UScalar.hcast_val_eq, hlo, show (2 ^ IScalarTy.I128.numBits : ℕ) = 2 ^ 128 by rfl]
    exact rxword_low _ _ h4 h7
  have hx0 : i3.val % 2 ^ 64 = 0 := by rw [h3]; exact Int.mul_emod_left _ _
  have hy0 : 0 ≤ (UScalar.hcast IScalarTy.I128 (i6 ||| core.convert.num.FromU64U32.from i7)).val := by
    rw [hy]; exact Int.natCast_nonneg _
  have hy1 : (UScalar.hcast IScalarTy.I128 (i6 ||| core.convert.num.FromU64U32.from i7)).val < 2 ^ 64 := by
    rw [hy]
    have : i4.val * 2 ^ 32 + i7.val < 2 ^ 64 := by omega
    exact_mod_cast this
  rw [i128_or_add _ _ hx0 hy0 hy1, h3, hy]
  unfold rxU
  rw [la0, la1, la2]
  exact rxword_sum _ _ _ h7 h4 h2
/-! ### `rx_mul` -/

set_option maxHeartbeats 2000000 in
@[simp] theorem u32_wmul_val' (x y : Std.U32) :
    (core.num.U32.wrapping_mul x y).val = x.val * y.val % 2 ^ 32 := by
  rw [core.num.U32.wrapping_mul_val_eq]; simp [U32.size_def, U32.numBits]

theorem sa_i128_from_u64 (x : Std.U64) :
    I128.Insts.CoreConvertFromU64.from x ⦃ r => r.val = x.val ⦄ := by
  simp only [I128.Insts.CoreConvertFromU64.from, WP.spec_ok]
  rw [UScalar.hcast_val_eq, IScalarTy.I128_numBits_eq]
  have := u64_lt' x
  exact bmod_small _ _ (by push_cast; omega) (by push_cast; omega)

attribute [local step] sa_i128_from_u64

theorem sa_hcast_i32_val (x : Std.U32) :
    (core.convert.num.FromI128I32.from (UScalar.hcast IScalarTy.I32 x)).val = Int.bmod x.val (2 ^ 32) := by
  simp [core.convert.num.FromI128I32.from_val_eq, UScalar.hcast_val_eq, IScalarTy.I32_numBits_eq]

theorem sa_bmod32_bounds (a : ℕ) (h : a < 2 ^ 32) : -2 ^ 31 ≤ Int.bmod (a : ℤ) (2 ^ 32) ∧ Int.bmod (a : ℤ) (2 ^ 32) < 2 ^ 31 :=
  bmod32_bounds a h

theorem sa_lprod (x y : ℕ) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : x * y ≤ 340282366920938463426481119284349108225 :=
  le_trans (Nat.mul_le_mul (Nat.le_pred_of_lt hx) (Nat.le_pred_of_lt hy)) (by norm_num)

theorem sa_sprod (x : ℕ) (y : ℤ) (hx : x < 2 ^ 64) (hy1 : -2 ^ 31 ≤ y) (hy2 : y < 2 ^ 31) :
    -2 ^ 127 ≤ (x : ℤ) * y ∧ (x : ℤ) * y ≤ 2 ^ 127 - 1 := by
  have h0 : (0 : ℤ) ≤ x := by positivity
  have h1 : (x : ℤ) < 2 ^ 64 := by exact_mod_cast hx
  constructor <;> nlinarith

theorem u128_wadd_val'' (x y : Std.U128) :
    (core.num.U128.wrapping_add x y).val = (x.val + y.val) % 2 ^ 128 := by
  rw [core.num.U128.wrapping_add_val_eq]; simp [U128.size, U128.numBits]

theorem sa_hcast_u128_val (x : Std.I128) : (IScalar.hcast UScalarTy.U128 x).val = (x.val % 2 ^ 128).toNat := by
  rw [IScalar.hcast_val_eq]; simp [UScalarTy.U128_numBits_eq]

set_option maxHeartbeats 4000000 in
/-- `rx_mul(x, y) = ⌊(X Y + 2^63)/2^64⌋ mod 2^96`: the vendor `__int128` form (three 64×64 products,
top limb in 32 bits), reduced to `rxmul64`. -/
theorem rx_mul_triple (a b : Std.Array Std.U32 3#usize) :
    preparation.strict_spectrum.rx_mul a b ⦃ r =>
      rxU r = asUnsigned 96 ((asSigned 96 (rxU a) * asSigned 96 (rxU b) + 2 ^ 63) / 2 ^ 64) ⦄ := by
  unfold preparation.strict_spectrum.rx_mul
  simp only [lift]
  step*
  all_goals
    have := u32_lt' i; have := u32_lt' i2; have := u32_lt' i5; have := u32_lt' i7
    have := u32_lt' i10; have := u32_lt' i11
    have hA : (core.convert.num.FromU64U32.from i ||| i4).val = i.val + i2.val * 2 ^ 32 := by
      rw [UScalar.val_or, fromU64U32_val, i4_post, fromU64U32_val, Nat.shiftLeft_eq]
      simp only [U64.size, U64.numBits]
      exact or32 _ _ (by omega) (by omega)
    have hB : (core.convert.num.FromU64U32.from i5 ||| i9).val = i5.val + i7.val * 2 ^ 32 := by
      rw [UScalar.val_or, fromU64U32_val, i9_post, fromU64U32_val, Nat.shiftLeft_eq]
      simp only [U64.size, U64.numBits]
      exact or32 _ _ (by omega) (by omega)
    have hAl : i.val + i2.val * 2 ^ 32 < 2 ^ 64 := by omega
    have hBl : i5.val + i7.val * 2 ^ 32 < 2 ^ 64 := by omega
    have hah := sa_bmod32_bounds i10.val (by omega)
    have hbh := sa_bmod32_bounds i11.val (by omega)
  all_goals try
    (rw [core.convert.num.FromU128U64.from_val_eq, core.convert.num.FromU128U64.from_val_eq, hA, hB, U128.max_eq]
     exact le_trans (sa_lprod _ _ hAl hBl) (by norm_num))
  all_goals try
    (have h15 : i15.val = 2 ^ 63 := by rw [i15_post]; norm_num [Nat.shiftLeft_eq, U128.size, U128.numBits]
     rw [i14_post, h15, core.convert.num.FromU128U64.from_val_eq, core.convert.num.FromU128U64.from_val_eq,
      hA, hB, U128.max_eq]
     exact le_trans (Nat.add_le_add_right (sa_lprod _ _ hAl hBl) _) (by norm_num))
  all_goals try
    (rw [i17_post, sa_hcast_i32_val, hA]
     have := sa_sprod _ _ hAl hbh.1 hbh.2
     first | (rw [I128.min_eq]; push_cast at this ⊢; linarith [this.1])
           | (rw [I128.max_eq]; push_cast at this ⊢; linarith [this.2]))
  all_goals try
    (rw [i21_post, sa_hcast_i32_val, hB]
     have := sa_sprod _ _ hBl hah.1 hah.2
     rw [mul_comm]
     first | (rw [I128.min_eq]; push_cast at this ⊢; linarith [this.1])
           | (rw [I128.max_eq]; push_cast at this ⊢; linarith [this.2]))
  have la0 : limb a 0 = i.val := by rw [i_post, limb_getElem]
  have la1 : limb a 1 = i2.val := by rw [i2_post, limb_getElem]
  have la2 : limb a 2 = i10.val := by rw [i10_post, limb_getElem]
  have lb0 : limb b 0 = i5.val := by rw [i5_post, limb_getElem]
  have lb1 : limb b 1 = i7.val := by rw [i7_post, limb_getElem]
  have lb2 : limb b 2 = i11.val := by rw [i11_post, limb_getElem]
  simp only [rxU, limb_make0, limb_make1, limb_make2, la0, la1, la2, lb0, lb1, lb2, UScalar.cast_val_eq,
    u32_wadd_val', u32_wmul_val', UScalarTy.U32_numBits_eq]
  set Z := core.num.U128.wrapping_add (core.num.U128.wrapping_add t0 (IScalar.hcast UScalarTy.U128 i19))
    (IScalar.hcast UScalarTy.U128 i22) with hZ
  have h26 : i26.val = Z.val % 2 ^ 64 / 2 ^ 32 := by
    rw [i26_post, UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.shiftRight_eq_div_pow]
  have h28 : i28.val = Z.val / 2 ^ 64 := by rw [i28_post, Nat.shiftRight_eq_div_pow]
  have h15 : i15.val = 2 ^ 63 := by rw [i15_post]; norm_num [Nat.shiftLeft_eq, U128.size, U128.numBits]
  have hZv : Z.val = ((((i.val + i2.val * 2 ^ 32) * (i5.val + i7.val * 2 ^ 32) + 2 ^ 63) / 2 ^ 64) +
      (((i.val + i2.val * 2 ^ 32 : ℕ) : ℤ) * Int.bmod (i11.val : ℤ) (2 ^ 32) % 2 ^ 128).toNat +
      (Int.bmod (i10.val : ℤ) (2 ^ 32) * ((i5.val + i7.val * 2 ^ 32 : ℕ) : ℤ) % 2 ^ 128).toNat) % 2 ^ 128 := by
    rw [hZ, u128_wadd_val'', u128_wadd_val'', sa_hcast_u128_val, sa_hcast_u128_val, i19_post, i22_post,
      i17_post, i21_post, sa_hcast_i32_val, sa_hcast_i32_val, hA, hB, t0_post, Nat.shiftRight_eq_div_pow,
      i16_post, i14_post, h15, core.convert.num.FromU128U64.from_val_eq, core.convert.num.FromU128U64.from_val_eq,
      hA, hB, Nat.mod_add_mod]
  rw [h26, h28, hZv]
  exact rxmul64 i.val i2.val i10.val i5.val i7.val i11.val (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)

/-! ### `mul_public` -/

/-- The correction word `t = ⌊(k b + 2^31)/2^32⌋` as an `rx` word (`|k b| ≤ 2^62`). -/
theorem tword (kb : ℤ) (h1 : -2 ^ 62 ≤ kb) (h2 : kb ≤ 2 ^ 62) (i8v t : ℕ)
    (hi8 : i8v = ((asUnsigned 64 kb + 2 ^ 31) % 2 ^ 64 + 2 ^ 62) % 2 ^ 64 / 2 ^ 32)
    (ht : t = (i8v + (2 ^ 64 - 2 ^ 30)) % 2 ^ 64) :
    t % 2 ^ 32 + t / 2 ^ 32 % 2 ^ 32 * 2 ^ 32 + t / 2 ^ 32 % 2 ^ 32 * 2 ^ 64 =
      asUnsigned 96 ((kb + 2 ^ 31) / 2 ^ 32) := by
  rw [asUnsigned] at hi8
  rw [asUnsigned]
  omega

theorem top_limb (x : Std.Array Std.U32 3#usize) :
    asSigned 96 (rxU x) / 2 ^ 64 = Int.bmod (limb x 2) 4294967296 := by
  unfold rxU
  rw [← rxword_sum _ _ _ (limb_lt x 0) (limb_lt x 1) (limb_lt x 2)]
  have := limb_lt x 0; have := limb_lt x 1
  omega

/-- `wrap96 (wrap96 P + Q)` from the two unsigned words. -/
theorem wrap_add96 (P Q : ℤ) :
    asSigned 96 ((asUnsigned 96 P + asUnsigned 96 Q) % 2 ^ 96) = wrap96 (wrap96 P + Q) := by
  unfold wrap96 asSigned asUnsigned
  split_ifs <;> omega

theorem i64_bound (k b : ℤ) (hk1 : -2 ^ 31 ≤ k) (hk2 : k < 2 ^ 31) (hb1 : -2 ^ 31 ≤ b) (hb2 : b < 2 ^ 31) :
    -2 ^ 62 ≤ k * b ∧ k * b ≤ 2 ^ 62 := by
  constructor <;> nlinarith

theorem i32_bounds (t : Std.I32) : -2 ^ 31 ≤ t.val ∧ t.val < 2 ^ 31 := by
  have h1 := t.hmin; have h2 := t.hmax
  simp only [IScalarTy.I32_numBits_eq] at h1 h2
  constructor <;> omega

theorem bmod32_bounds' (a : ℕ) : -2 ^ 31 ≤ Int.bmod (a : ℤ) 4294967296 ∧ Int.bmod (a : ℤ) 4294967296 < 2 ^ 31 := by
  have h1 := Int.le_bmod (x := (a : ℤ)) (m := 4294967296) (by norm_num)
  have h2 := Int.bmod_lt (x := (a : ℤ)) (m := 4294967296) (by norm_num)
  constructor <;> omega

set_option maxHeartbeats 4000000 in
/-- `mul_public(x, r, tail)` is the corrected product `cmul` of `Spec.SelfAdjoint`. -/
theorem mul_public_triple (x r : Std.Array Std.U32 3#usize) (tail : Std.I32) :
    preparation.strict_spectrum.mul_public x r tail ⦃ res =>
      asSigned 96 (rxU res) = cmul (asSigned 96 (rxU x)) (asSigned 96 (rxU r)) tail.val ⦄ := by
  have hk : (core.convert.num.FromI64I32.from (UScalar.hcast IScalarTy.I32 (x.val[2]'(by simp))) : Std.I64).val =
      Int.bmod (limb x 2) 4294967296 := by
    rw [core.convert.num.FromI64I32.from_val_eq, UScalar.hcast_val_eq, limb_getElem]; rfl
  have hb : (core.convert.num.FromI64I32.from tail).val = tail.val := core.convert.num.FromI64I32.from_val_eq _
  obtain ⟨kb1, kb2⟩ := i64_bound _ _ (bmod32_bounds' (limb x 2)).1 (bmod32_bounds' (limb x 2)).2
    (i32_bounds tail).1 (i32_bounds tail).2
  unfold preparation.strict_spectrum.mul_public
  simp only [lift]
  step*
  all_goals try (rw [I64.min_eq]; rw [← i_post] at hk; rw [hk, hb]; linarith)
  all_goals try (rw [I64.max_eq]; rw [← i_post] at hk; rw [hk, hb]; linarith)
  step with rx_mul_triple x r as ⟨a, ha⟩
  step as ⟨i11, hi11⟩
  step with rx_add_triple a _ as ⟨res, hres⟩
  rw [hres]
  rw [← i_post] at hk
  have hT := tword (Int.bmod (limb x 2) 4294967296 * tail.val) kb1 kb2 i8.val
    (core.num.U64.wrapping_sub i8 i9).val
    (by rw [i8_post, u64_wadd_val', u64_wadd_val', IScalar.hcast_val_eq, i3_post, hk, hb, i5_post, i7_post,
      Nat.shiftRight_eq_div_pow, show U64.size = 2 ^ 64 by simp [U64.size_def, U64.numBits]]; rfl)
    (by rw [u64_wsub_val', i9_post, show U64.size = 2 ^ 64 by simp [U64.size_def, U64.numBits]]; rfl)
  have htw : rxU (Std.Array.make 3#usize [UScalar.cast UScalarTy.U32 (core.num.U64.wrapping_sub i8 i9),
      UScalar.cast UScalarTy.U32 i11, UScalar.cast UScalarTy.U32 i11] (by simp)) =
      asUnsigned 96 ((Int.bmod (limb x 2) 4294967296 * tail.val + 2 ^ 31) / 2 ^ 32) := by
    simp only [rxU, limb_make0, limb_make1, limb_make2, castU32_val, hi11, Nat.shiftRight_eq_div_pow]
    exact hT
  rw [ha, htw, wrap_add96]
  simp only [cmul, rxMul, top_limb x]
/-! ### Pass 1: the integer splits -/

theorem val_of_map {α : Type} (v : α → ℤ) (l : List α) (N : ℕ) (G : ℕ → ℤ)
    (h : l.map v = (List.range N).map G) (p : ℕ) (hp : p < l.length) : v (l[p]'hp) = G p := by
  have hlen : (l.map v).length = ((List.range N).map G).length := by rw [h]
  simp only [List.length_map, List.length_range] at hlen
  have := List.getElem_of_eq h (by simpa using hp)
  simpa using this

theorem map_set_eq {α : Type} (v : α → ℤ) (l : List α) (N j : ℕ) (x : α) (f g : ℕ → ℤ)
    (hl : l.map v = (List.range N).map f) (hx : v x = g j) (hj : j < N)
    (hfg : ∀ k < N, k ≠ j → f k = g k) : (l.set j x).map v = (List.range N).map g := by
  rw [List.map_set, hl]
  apply List.ext_getElem?
  intro k
  by_cases h : j = k
  · subst k
    rw [List.getElem?_set_self (by simpa using hj), List.getElem?_map, List.getElem?_range hj]
    exact congrArg some hx
  · rw [List.getElem?_set_ne h]
    by_cases hk : k < N
    · rw [List.getElem?_map, List.getElem?_map, List.getElem?_range hk]
      exact congrArg some (hfg k hk (Ne.symm h))
    · have hle := Nat.le_of_not_gt hk
      rw [List.getElem?_eq_none (by simpa using hle), List.getElem?_eq_none (by simpa using hle)]

theorem len_of_map {α : Type} (v : α → ℤ) (l : List α) (N : ℕ) (G : ℕ → ℤ)
    (h : l.map v = (List.range N).map G) : l.length = N := by
  have := congrArg List.length h; simpa using this

/-- The inner loop of a split level: block at `i`, `a[i+j+k] += a[i+j-k]` for `j < k`. -/
theorem split_j_triple (hn k i : ℕ) (F : ℕ → ℤ) (hk : 0 < k) (hi : 2 * k ≤ i) (hblk : i + 2 * k ≤ hn)
    (hhn : hn ≤ 1024) (hF : ∀ p < hn, |F p| < 2 ^ 30) (kk ii : Std.Usize) (hkk : kk.val = k)
    (hii : ii.val = i) :
    ∀ (a : Slice Std.I32) (j : Std.Usize), j.val ≤ k →
      a.val.map (·.val) = (List.range hn).map
        (fun p => if i + k ≤ p ∧ p < i + k + j.val then F p + F (p - 2 * k) else F p) →
      preparation.strict_spectrum.selfadj_fft_loop0_loop0_loop0 a kk ii j ⦃ r =>
        r.val.map (·.val) = (List.range hn).map
          (fun p => if i + k ≤ p ∧ p < i + 2 * k then F p + F (p - 2 * k) else F p) ⦄ := by
  intro a j hj hav
  unfold preparation.strict_spectrum.selfadj_fft_loop0_loop0_loop0
  apply loop.spec_decr_nat (fun st : Slice Std.I32 × Std.Usize => k - st.2.val)
    (fun st => st.2.val ≤ k ∧ st.1.val.map (·.val) = (List.range hn).map
        (fun p => if i + k ≤ p ∧ p < i + k + st.2.val then F p + F (p - 2 * k) else F p))
  · rintro ⟨b, jj⟩ ⟨hjj, hbv⟩
    dsimp only at hjj hbv ⊢
    have hbl := len_of_map _ _ _ _ hbv
    unfold preparation.strict_spectrum.selfadj_fft_loop0_loop0_loop0.body
    by_cases hjk : jj.val < k
    · rw [ite_eq_left (by rw [UScalar.lt_equiv, hkk]; exact hjk)]
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨v, hv⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      have ev : v.val = F (i + jj.val - k) := by
        rw [hv, val_of_map _ _ _ _ hbv, ite_eq_right (by omega), hi2, hi1, hii, hkk]
      have e4 : i4.val = F (i + jj.val + k) := by
        rw [hi4, val_of_map _ _ _ _ hbv, ite_eq_right (by omega), hi3, hi1, hii, hkk]
      have b1 := hF (i + jj.val - k) (by omega)
      have b2 := hF (i + jj.val + k) (by omega)
      rw [abs_lt] at b1 b2
      step as ⟨i5, hi5⟩
      step as ⟨s, hs⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hs, Slice.set_val_eq]
      apply map_set_eq _ _ hn _ _ _ _ hbv
      · rw [hi5, ev, e4, hi3, hi1, hii, hkk, ite_eq_left (by omega)]
        rw [show i + jj.val + k - 2 * k = i + jj.val - k by omega]
      · rw [hi3, hi1, hii, hkk]; omega
      · intro m hm hmj
        rw [hi3, hi1, hii, hkk] at hmj
        rw [hj1]
        by_cases hm' : i + k ≤ m ∧ m < i + k + jj.val
        · rw [ite_eq_left hm', ite_eq_left (by omega)]
        · rw [ite_eq_right hm', ite_eq_right (by omega)]
    · rw [ite_eq_right (by rw [UScalar.lt_equiv, hkk]; exact hjk), WP.spec_ok]
      show b.val.map (·.val) = _
      rw [hbv, show jj.val = k by omega, show i + k + k = i + 2 * k by ring]
  · exact ⟨hj, hav⟩

/-- Contents during the block loop of a split level: blocks starting at `≥ i + 2k` are done. -/
def splitDone (hn k : ℕ) (F : ℕ → ℤ) (i p : ℕ) : ℤ :=
  if i + 2 * k ≤ p ∧ p < hn ∧ k ≤ p % (2 * k) then F p + F (p - 2 * k) else F p

theorem mod_block (k t p : ℕ) (hk : 0 < k) (h1 : 2 * k * t ≤ p) (h2 : p < 2 * k * t + 2 * k) :
    p % (2 * k) = p - 2 * k * t := by
  have hpos : 0 < 2 * k := Nat.mul_pos (by decide) hk
  have lo : t ≤ p / (2 * k) := (Nat.le_div_iff_mul_le hpos).mpr (by rw [Nat.mul_comm]; exact h1)
  have hi : p / (2 * k) < t + 1 := (Nat.div_lt_iff_lt_mul hpos).mpr (by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm t]
    exact h2)
  rw [Nat.mod_eq_sub_mul_div, Nat.le_antisymm (Nat.le_of_lt_succ hi) lo]

theorem splitDone_step (hn k i p : ℕ) (F : ℕ → ℤ) (hk : 0 < k) (hi2 : 2 * k ≤ i) (hp : p < hn)
    (hm : i ≤ p → p < i + 2 * k → p % (2 * k) = p - i) :
    (if i + k ≤ p ∧ p < i + 2 * k then splitDone hn k F i p + splitDone hn k F i (p - 2 * k)
      else splitDone hn k F i p) = splitDone hn k F (i - 2 * k) p := by
  unfold splitDone
  rw [show i - 2 * k + 2 * k = i by omega]
  by_cases h1 : i ≤ p ∧ p < i + 2 * k
  · have := hm h1.1 h1.2
    split_ifs <;> omega
  · split_ifs <;> omega

theorem splitDone_bound (hn k : ℕ) (F : ℕ → ℤ) (hF : ∀ p < hn, |F p| < 2 ^ 29) (i p : ℕ) (hp : p < hn) :
    |splitDone hn k F i p| < 2 ^ 30 := by
  unfold splitDone
  split_ifs with h
  · have h1 := hF p hp; have h2 := hF (p - 2 * k) (by omega)
    rw [abs_lt] at h1 h2 ⊢; constructor <;> linarith
  · have := hF p hp; linarith

/-- The block loop of a split level (blocks from the last one down to the second). -/
theorem split_i_triple (hn k : ℕ) (F : ℕ → ℤ) (hk : 0 < k) (hhn : hn ≤ 1024)
    (hF : ∀ p < hn, |F p| < 2 ^ 29) (kk dk : Std.Usize) (hkk : kk.val = k) (hdk : dk.val = 2 * k) :
    ∀ (a : Slice Std.I32) (ii : Std.Usize), (∃ t, ii.val = 2 * k * t) → ii.val + 2 * k ≤ hn →
      a.val.map (·.val) = (List.range hn).map (splitDone hn k F ii.val) →
      preparation.strict_spectrum.selfadj_fft_loop0_loop0 a kk dk ii ⦃ r =>
        r.val.map (·.val) = (List.range hn).map (splitDone hn k F 0) ⦄ := by
  intro a ii hii hb hav
  unfold preparation.strict_spectrum.selfadj_fft_loop0_loop0
  apply loop.spec_decr_nat (fun st : Slice Std.I32 × Std.Usize => st.2.val)
    (fun st => (∃ t, st.2.val = 2 * k * t) ∧ st.2.val + 2 * k ≤ hn ∧
      st.1.val.map (·.val) = (List.range hn).map (splitDone hn k F st.2.val))
  · rintro ⟨b, i⟩ ⟨⟨t, ht⟩, hib, hbv⟩
    dsimp only at ht hib hbv ⊢
    unfold preparation.strict_spectrum.selfadj_fft_loop0_loop0.body
    by_cases h0 : 0 < i.val
    · rw [ite_eq_left (by rw [gt_iff_lt, UScalar.lt_equiv]; simpa using h0)]
      have ht1 : 1 ≤ t := by
        rcases Nat.eq_zero_or_pos t with h | h
        · rw [h, mul_zero] at ht; omega
        · exact h
      have h2k : 2 * k ≤ i.val := by
        rw [ht]; calc 2 * k = 2 * k * 1 := by ring
          _ ≤ 2 * k * t := Nat.mul_le_mul_left _ ht1
      step with split_j_triple hn k i.val (splitDone hn k F i.val) hk h2k hib hhn
        (fun p hp => splitDone_bound hn k F hF i.val p hp) kk i hkk rfl b 0#usize (by simp) (by
          rw [hbv]; apply List.map_congr_left; intro p _
          rw [ite_eq_right (by simp)]) as ⟨b1, hb1⟩
      step as ⟨i1, hi1⟩
      have hi1v : i1.val = i.val - 2 * k := by rw [hi1, hdk]
      refine ⟨⟨t - 1, by rw [hi1v, ht, Nat.mul_sub, mul_one]⟩, by omega, ?_, by omega⟩
      rw [hb1]
      apply List.map_congr_left
      intro p hp
      rw [List.mem_range] at hp
      rw [hi1v]
      have hm : i.val ≤ p → p < i.val + 2 * k → p % (2 * k) = p - i.val := by
        intro h1 h2; rw [ht] at h1 h2 ⊢; exact mod_block k t p hk h1 h2
      exact splitDone_step hn k i.val p F hk h2k hp hm
    · rw [ite_eq_right (by rw [gt_iff_lt, UScalar.lt_equiv]; simpa using h0), WP.spec_ok]
      show b.val.map (·.val) = _
      rw [hbv, show i.val = 0 by omega]
  · exact ⟨hii, hb, hav⟩

/-- The first block of a split level: `a[j + k] *= 2` for `j < k`. -/
theorem split_double_triple (hn k : ℕ) (G : ℕ → ℤ) (h2k : 2 * k ≤ hn) (hhn : hn ≤ 1024)
    (hG : ∀ p < hn, |G p| < 2 ^ 30) (kk : Std.Usize) (hkk : kk.val = k) :
    ∀ (a : Slice Std.I32) (j : Std.Usize), j.val ≤ k →
      a.val.map (·.val) = (List.range hn).map (fun p => if k ≤ p ∧ p < k + j.val then 2 * G p else G p) →
      preparation.strict_spectrum.selfadj_fft_loop0_loop1 a kk j ⦃ r =>
        r.val.map (·.val) = (List.range hn).map (fun p => if k ≤ p ∧ p < 2 * k then 2 * G p else G p) ⦄ := by
  intro a j hj hav
  unfold preparation.strict_spectrum.selfadj_fft_loop0_loop1
  apply loop.spec_decr_nat (fun st : Slice Std.I32 × Std.Usize => k - st.2.val)
    (fun st => st.2.val ≤ k ∧ st.1.val.map (·.val) = (List.range hn).map
        (fun p => if k ≤ p ∧ p < k + st.2.val then 2 * G p else G p))
  · rintro ⟨b, jj⟩ ⟨hjj, hbv⟩
    dsimp only at hjj hbv ⊢
    have hbl := len_of_map _ _ _ _ hbv
    unfold preparation.strict_spectrum.selfadj_fft_loop0_loop1.body
    by_cases hjk : jj.val < k
    · rw [ite_eq_left (by rw [UScalar.lt_equiv, hkk]; exact hjk)]
      step as ⟨i1, hi1⟩
      step as ⟨v, hv⟩
      have ev : v.val = G (jj.val + k) := by
        rw [hv, val_of_map _ _ _ _ hbv, ite_eq_right (by omega), hi1, hkk]
      have b1 := hG (jj.val + k) (by omega)
      rw [abs_lt] at b1
      step as ⟨i2, hi2⟩
      step as ⟨s, hs⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hs, Slice.set_val_eq]
      apply map_set_eq _ _ hn _ _ _ _ hbv
      · rw [hi2, ev, hi1, hkk, ite_eq_left (by omega)]; ring
      · rw [hi1, hkk]; omega
      · intro m hm hmj
        rw [hi1, hkk] at hmj
        rw [hj1]
        by_cases hm' : k ≤ m ∧ m < k + jj.val
        · rw [ite_eq_left hm', ite_eq_left (by omega)]
        · rw [ite_eq_right hm', ite_eq_right (by omega)]
    · rw [ite_eq_right (by rw [UScalar.lt_equiv, hkk]; exact hjk), WP.spec_ok]
      show b.val.map (·.val) = _
      rw [hbv, show jj.val = k by omega, show k + k = 2 * k by ring]
  · exact ⟨hj, hav⟩

theorem splitUpTo_bound (hn : ℕ) (a : ℕ → ℤ) (B : ℤ) (ha : ∀ p, |a p| ≤ B) :
    ∀ L p, |splitUpTo hn a L p| ≤ 2 ^ L * B := by
  intro L
  induction L with
  | zero => intro p; simpa [splitUpTo] using ha p
  | succ L ih =>
    intro p
    simp only [splitUpTo, splitLevel]
    have hB : 0 ≤ B := le_trans (abs_nonneg _) (ha 0)
    split_ifs
    · have h1 := ih p; have h2 := ih (p - 2 * 2 ^ L)
      calc _ ≤ |splitUpTo hn a L p| + |splitUpTo hn a L (p - 2 * 2 ^ L)| := abs_add_le _ _
        _ ≤ 2 ^ (L + 1) * B := by rw [pow_succ]; linarith
    · rw [abs_mul, abs_two]
      have := ih p
      calc _ ≤ 2 * (2 ^ L * B) := by linarith
        _ = 2 ^ (L + 1) * B := by ring
    · have := ih p
      calc _ ≤ 2 ^ L * B := this
        _ ≤ 2 ^ (L + 1) * B := by
          apply mul_le_mul_of_nonneg_right _ hB
          exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- One split level equals `splitLevel` on the positions `< hn`. -/
theorem level_eq (hn lk p : ℕ) (F : ℕ → ℤ) (hp : p < hn) :
    (if 2 ^ lk ≤ p ∧ p < 2 * 2 ^ lk then 2 * splitDone hn (2 ^ lk) F 0 p else splitDone hn (2 ^ lk) F 0 p) =
      splitLevel hn lk F p := by
  have hk : 0 < 2 ^ lk := by positivity
  unfold splitLevel splitDone
  generalize 2 ^ lk = k at hk ⊢
  by_cases h : p < 2 * k
  · have hm : p % (2 * k) = p := Nat.mod_eq_of_lt h
    split_ifs <;> omega
  · split_ifs <;> omega

theorem pow_split (L lk : ℕ) (h : lk < L) : ∃ t, 2 ^ (L + 1) - 2 * 2 ^ lk = 2 * 2 ^ lk * t := by
  refine ⟨2 ^ (L - lk) - 1, ?_⟩
  have e : 2 ^ (L + 1) = 2 * 2 ^ lk * 2 ^ (L - lk) := by
    rw [mul_assoc, ← pow_add, ← pow_succ']; congr 1; omega
  rw [e, Nat.mul_sub, mul_one]

/-- Pass 1 of `selfadj_fft`: the levels `k = 2^lk < qn`; the result is `splitUpTo hn a₀ (L)`
(`hn = 2^(L+1)`, `qn = 2^L`), for inputs `|a₀| ≤ 16822`. -/
theorem split_levels_triple (L : ℕ) (hL : L ≤ 8) (a0 : ℕ → ℤ) (ha0 : ∀ p, |a0 p| ≤ 16822)
    (hnU qnU : Std.Usize) (hhn : hnU.val = 2 ^ (L + 1)) (hqn : qnU.val = 2 ^ L) :
    ∀ (a : Slice Std.I32) (kU : Std.Usize) (lk : ℕ), kU.val = 2 ^ lk → lk ≤ L →
      a.val.map (·.val) = (List.range (2 ^ (L + 1))).map (splitUpTo (2 ^ (L + 1)) a0 lk) →
      preparation.strict_spectrum.selfadj_fft_loop0 a hnU qnU kU ⦃ r =>
        r.val.map (·.val) = (List.range (2 ^ (L + 1))).map (splitUpTo (2 ^ (L + 1)) a0 L) ⦄ := by
  intro a kU lk hk hlk hav
  have hn1024 : 2 ^ (L + 1) ≤ 1024 := by
    calc 2 ^ (L + 1) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 1024 := by norm_num
  have hbound : ∀ l ≤ L, ∀ p, |splitUpTo (2 ^ (L + 1)) a0 l p| < 2 ^ 29 := by
    intro l hl p
    have h1 := splitUpTo_bound (2 ^ (L + 1)) a0 16822 ha0 l p
    have h2 : (2 : ℤ) ^ l ≤ 2 ^ 8 := pow_le_pow_right₀ (by norm_num) (by omega)
    calc _ ≤ 2 ^ l * 16822 := h1
      _ ≤ 2 ^ 8 * 16822 := by linarith
      _ < 2 ^ 29 := by norm_num
  unfold preparation.strict_spectrum.selfadj_fft_loop0
  apply loop.spec_decr_nat (fun st : Slice Std.I32 × Std.Usize => 2 ^ L - st.2.val)
    (fun st => ∃ l, st.2.val = 2 ^ l ∧ l ≤ L ∧
      st.1.val.map (·.val) = (List.range (2 ^ (L + 1))).map (splitUpTo (2 ^ (L + 1)) a0 l))
  · rintro ⟨b, kk⟩ ⟨l, hkl, hl, hbv⟩
    dsimp only at hkl hl hbv ⊢
    unfold preparation.strict_spectrum.selfadj_fft_loop0.body
    have hkpos : 0 < 2 ^ l := by positivity
    by_cases hlt : l < L
    · have hkq : kk.val < qnU.val := by
        rw [hkl, hqn]; exact Nat.pow_lt_pow_right (by norm_num) hlt
      have h2k : 2 * 2 ^ l ≤ 2 ^ L := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hlt
      have hLL : 2 ^ L < 2 ^ (L + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      rw [ite_eq_left (by rw [UScalar.lt_equiv]; exact hkq)]
      step as ⟨dk, hdk⟩
      step as ⟨i, hi⟩
      set F := splitUpTo (2 ^ (L + 1)) a0 l with hF
      have hdk' : dk.val = 2 * 2 ^ l := by rw [hdk, hkl]
      have hiv : i.val = 2 ^ (L + 1) - 2 * 2 ^ l := by rw [hi, hhn, hdk']
      step with split_i_triple (2 ^ (L + 1)) (2 ^ l) F hkpos hn1024
        (fun p _ => hbound l hl p) kk dk hkl hdk' b i (by rw [hiv]; exact pow_split L l hlt)
        (by rw [hiv]; omega) (by
          rw [hbv, hiv]; apply List.map_congr_left; intro p hp
          rw [List.mem_range] at hp
          unfold splitDone; rw [ite_eq_right (by omega)]) as ⟨b1, hb1⟩
      step with split_double_triple (2 ^ (L + 1)) (2 ^ l) (splitDone (2 ^ (L + 1)) (2 ^ l) F 0)
        (by omega) hn1024 (fun p hp => splitDone_bound _ _ F (fun q _ => hbound l hl q) 0 p hp) kk hkl
        b1 0#usize (by simp) (by
          rw [hb1]; apply List.map_congr_left; intro p _
          rw [ite_eq_right (by simp)]) as ⟨b2, hb2⟩
      step as ⟨k1, hk1⟩
      refine ⟨⟨l + 1, by rw [hk1, hkl, pow_succ], by omega, ?_⟩, by rw [hk1, hkl]; omega⟩
      rw [hb2]
      apply List.map_congr_left
      intro p hp
      rw [List.mem_range] at hp
      exact level_eq _ l p F hp
    · have hlL : l = L := by omega
      rw [ite_eq_right (by rw [UScalar.lt_equiv, hkl, hqn, hlL]; omega), WP.spec_ok]
      show b.val.map (·.val) = _
      rw [hbv, hlL]
  · exact ⟨lk, hk, hlk, hav⟩

/-! ### Conversion and the `√2` merge -/

/-- The signed value of an `rx` word. -/
def rxV (w : Std.Array Std.U32 3#usize) : ℤ := asSigned 96 (rxU w)

theorem rxU_lt (w : Std.Array Std.U32 3#usize) : rxU w < 2 ^ 96 := by
  unfold rxU; have := limb_lt w 0; have := limb_lt w 1; have := limb_lt w 2; omega

theorem wrap_add_u (u v : ℕ) (hu : u < 2 ^ 96) (hv : v < 2 ^ 96) :
    asSigned 96 ((u + v) % 2 ^ 96) = wrap96 (asSigned 96 u + asSigned 96 v) := by
  unfold wrap96 asSigned asUnsigned
  rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv]
  split_ifs <;> omega

theorem wrap_sub_u (u v : ℕ) (hu : u < 2 ^ 96) (hv : v < 2 ^ 96) :
    asSigned 96 ((u + (2 ^ 96 - v)) % 2 ^ 96) = wrap96 (asSigned 96 u - asSigned 96 v) := by
  unfold wrap96 asSigned asUnsigned
  rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv]
  split_ifs <;> omega

theorem conv_arith (x : ℤ) (h1 : -2 ^ 31 ≤ x) (h2 : x < 2 ^ 31) :
    asSigned 96 (0 + 0 * 2 ^ 32 + (x % 2 ^ 32).toNat * 2 ^ 64) = x * 2 ^ 64 := by
  unfold asSigned
  split_ifs <;> omega

theorem conv_val (x : Std.I32) (h : [0#u32, 0#u32, IScalar.hcast UScalarTy.U32 x].length = (3#usize).val) :
    rxV (Std.Array.make 3#usize [0#u32, 0#u32, IScalar.hcast UScalarTy.U32 x] h) = x.val * 2 ^ 64 := by
  unfold rxV rxU
  rw [limb_make0, limb_make1, limb_make2, IScalar.hcast_val_eq]
  have := i32_bounds x
  simpa using conv_arith x.val this.1 this.2

/-- The conversion loop `d[j] = a[j] · 2^64` (`j < hn`). -/
theorem conv_triple (hn : ℕ) (hhn : hn ≤ 1024) (a : Slice Std.I32) (A : ℕ → ℤ)
    (ha : a.val.map (·.val) = (List.range hn).map A) (D0 : ℕ → ℤ) (hnU : Std.Usize) (hhnU : hnU.val = hn) :
    ∀ (d : Slice (Std.Array Std.U32 3#usize)) (j : Std.Usize), j.val ≤ hn →
      d.val.map rxV = (List.range hn).map (fun p => if p < j.val then A p * 2 ^ 64 else D0 p) →
      preparation.strict_spectrum.selfadj_fft_loop1 d a hnU j ⦃ r =>
        r.val.map rxV = (List.range hn).map (fun p => A p * 2 ^ 64) ⦄ := by
  intro d j hj hdv
  have hal := len_of_map _ _ _ _ ha
  unfold preparation.strict_spectrum.selfadj_fft_loop1
  apply loop.spec_decr_nat (fun st : Slice (Std.Array Std.U32 3#usize) × Std.Usize => hn - st.2.val)
    (fun st => st.2.val ≤ hn ∧ st.1.val.map rxV = (List.range hn).map
        (fun p => if p < st.2.val then A p * 2 ^ 64 else D0 p))
  · rintro ⟨b, jj⟩ ⟨hjj, hbv⟩
    dsimp only at hjj hbv ⊢
    have hbl := len_of_map _ _ _ _ hbv
    unfold preparation.strict_spectrum.selfadj_fft_loop1.body
    by_cases hjk : jj.val < hn
    · rw [ite_eq_left (by rw [UScalar.lt_equiv, hhnU]; exact hjk)]
      simp only [lift]
      step as ⟨x, hx⟩
      step as ⟨s, hs⟩
      have hmax : jj.val + (1#usize : Std.Usize).val ≤ Usize.max := by
        rw [show (1#usize : Std.Usize).val = 1 by simp]
        exact (Nat.succ_le_of_lt hjk).trans (hhn.trans (by scalar_tac))
      step with Usize.add_spec (x := jj) (y := 1#usize) hmax as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hs, Slice.set_val_eq]
      apply map_set_eq _ _ hn _ _ _ _ hbv
      · rw [conv_val, ite_eq_left (by omega)]
        congr 1
        rw [hx]; exact val_of_map _ _ _ _ ha _ _
      · omega
      · intro m hm hmj
        rw [hj1]
        by_cases hm' : m < jj.val
        · rw [ite_eq_left hm', ite_eq_left (by omega)]
        · rw [ite_eq_right hm', ite_eq_right (by omega)]
    · rw [ite_eq_right (by rw [UScalar.lt_equiv, hhnU]; exact hjk), WP.spec_ok]
      show b.val.map rxV = _
      rw [hbv]
      apply List.map_congr_left
      intro p hp
      rw [List.mem_range] at hp
      rw [ite_eq_left (by omega)]
  · exact ⟨hj, hdv⟩

theorem rx_add_v (a b : Std.Array Std.U32 3#usize) :
    preparation.strict_spectrum.rx_add a b ⦃ r => rxV r = wrap96 (rxV a + rxV b) ⦄ := by
  have h := rx_add_triple a b
  apply WP.spec_mono h
  intro r hr
  unfold rxV; rw [hr]; exact wrap_add_u _ _ (rxU_lt a) (rxU_lt b)

theorem rx_sub_v (a b : Std.Array Std.U32 3#usize) :
    preparation.strict_spectrum.rx_sub a b ⦃ r => rxV r = wrap96 (rxV a - rxV b) ⦄ := by
  have h := rx_sub_triple a b
  apply WP.spec_mono h
  intro r hr
  unfold rxV; rw [hr]; exact wrap_sub_u _ _ (rxU_lt a) (rxU_lt b)

theorem mul_public_v (x r : Std.Array Std.U32 3#usize) (tail : Std.I32) :
    preparation.strict_spectrum.mul_public x r tail ⦃ res => rxV res = cmul (rxV x) (rxV r) tail.val ⦄ :=
  mul_public_triple x r tail

/-- The `√2` merge: `(d_j, d_{j+qn}) ← (d_j + t, d_j − t)`, `t = cmul(d_{j+qn}, √2)`. -/
theorem sqrt2_triple (qn : ℕ) (hqn : qn ≤ 512) (D : ℕ → ℤ) (cs ct : ℤ)
    (hcs : rxV preparation.strict_spectrum.SQRT2 = cs) (hct : preparation.strict_spectrum.SQRT2_TAIL.val = ct)
    (qnU : Std.Usize) (hqnU : qnU.val = qn) :
    ∀ (d : Slice (Std.Array Std.U32 3#usize)) (j : Std.Usize), j.val ≤ qn →
      d.val.map rxV = (List.range (2 * qn)).map (fun p =>
        if p < j.val then wrap96 (D p + cmul (D (p + qn)) cs ct)
        else if qn ≤ p ∧ p < qn + j.val then wrap96 (D (p - qn) - cmul (D p) cs ct) else D p) →
      preparation.strict_spectrum.selfadj_fft_loop2 d qnU j ⦃ r =>
        r.val.map rxV = (List.range (2 * qn)).map (fun p =>
          if p < qn then wrap96 (D p + cmul (D (p + qn)) cs ct)
          else if p < 2 * qn then wrap96 (D (p - qn) - cmul (D p) cs ct) else D p) ⦄ := by
  intro d j hj hdv
  unfold preparation.strict_spectrum.selfadj_fft_loop2
  apply loop.spec_decr_nat (fun st : Slice (Std.Array Std.U32 3#usize) × Std.Usize => qn - st.2.val)
    (fun st => st.2.val ≤ qn ∧ st.1.val.map rxV = (List.range (2 * qn)).map (fun p =>
        if p < st.2.val then wrap96 (D p + cmul (D (p + qn)) cs ct)
        else if qn ≤ p ∧ p < qn + st.2.val then wrap96 (D (p - qn) - cmul (D p) cs ct) else D p))
  · rintro ⟨b, jj⟩ ⟨hjj, hbv⟩
    dsimp only at hjj hbv ⊢
    have hbl := len_of_map _ _ _ _ hbv
    unfold preparation.strict_spectrum.selfadj_fft_loop2.body
    by_cases hjk : jj.val < qn
    · rw [ite_eq_left (by rw [UScalar.lt_equiv, hqnU]; exact hjk)]
      step as ⟨i, hi⟩
      step as ⟨x, hx⟩
      step with mul_public_v x preparation.strict_spectrum.SQRT2 preparation.strict_spectrum.SQRT2_TAIL
        as ⟨xz, hxz⟩
      step as ⟨a1, ha1⟩
      step with rx_sub_v a1 xz as ⟨a2, ha2⟩
      step as ⟨d1, hd1⟩
      step as ⟨a3, ha3⟩
      step with rx_add_v a3 xz as ⟨a4, ha4⟩
      step as ⟨s, hs⟩
      step as ⟨j1, hj1⟩
      have ex : rxV x = D (jj.val + qn) := by
        rw [hx, val_of_map _ _ _ _ hbv, hi, hqnU, ite_eq_right (by omega), ite_eq_right (by omega)]
      have ea1 : rxV a1 = D jj.val := by
        rw [ha1, val_of_map _ _ _ _ hbv, ite_eq_right (by omega), ite_eq_right (by omega)]
      have hd1v : d1.val.map rxV = (List.range (2 * qn)).map (fun p =>
          if p < jj.val then wrap96 (D p + cmul (D (p + qn)) cs ct)
          else if qn ≤ p ∧ p < qn + (jj.val + 1) then wrap96 (D (p - qn) - cmul (D p) cs ct) else D p) := by
        rw [hd1, Slice.set_val_eq]
        apply map_set_eq _ _ (2 * qn) _ _ _ _ hbv
        · rw [ha2, hxz, ex, ea1, hcs, hct, hi, hqnU, ite_eq_right (by omega), ite_eq_left (by omega),
            show jj.val + qn - qn = jj.val by omega]
        · rw [hi, hqnU]; omega
        · intro m hm hmi
          rw [hi, hqnU] at hmi
          by_cases h1 : m < jj.val
          · rw [ite_eq_left h1, ite_eq_left h1]
          · rw [ite_eq_right h1, ite_eq_right h1]
            by_cases h2 : qn ≤ m ∧ m < qn + jj.val
            · rw [ite_eq_left h2, ite_eq_left (by omega)]
            · rw [ite_eq_right h2, ite_eq_right (by omega)]
      have ea3 : rxV a3 = D jj.val := by
        rw [ha3, val_of_map _ _ _ _ hd1v, ite_eq_right (by omega), ite_eq_right (by omega)]
      refine ⟨by omega, ?_, by omega⟩
      rw [hs, Slice.set_val_eq]
      apply map_set_eq _ _ (2 * qn) _ _ _ _ hd1v
      · rw [ha4, hxz, ex, ea3, hcs, hct, hj1, ite_eq_left (by omega)]
      · omega
      · intro m hm hmj
        rw [hj1]
        by_cases h1 : m < jj.val
        · rw [ite_eq_left h1, ite_eq_left (show m < jj.val + 1 by omega)]
        · rw [ite_eq_right h1, ite_eq_right (show ¬ (m < jj.val + 1) by omega)]
    · rw [ite_eq_right (by rw [UScalar.lt_equiv, hqnU]; exact hjk), WP.spec_ok]
      show b.val.map rxV = _
      rw [hbv, show jj.val = qn by omega]
      apply List.map_congr_left
      intro p hp
      rw [List.mem_range] at hp
      by_cases h1 : p < qn
      · rw [ite_eq_left h1, ite_eq_left h1]
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left (by omega), ite_eq_left (by omega)]
  · exact ⟨hj, hdv⟩

/-! ### The merges -/

/-- One block of a merge level: `(d_p, d_{p+k}) ← (d_p + t, d_p − t)`, `t = cmul(d_{p+k}, r)`,
`p = mj + i`, `i < k`. -/
theorem merge_inner_triple (N k mj : ℕ) (D : ℕ → ℤ) (cr ct : ℤ) (r : Std.Array Std.U32 3#usize)
    (tail : Std.I32) (hr : rxV r = cr) (ht : tail.val = ct) (hblk : mj + 2 * k ≤ N) (hN : N ≤ 1024)
    (kU mjU : Std.Usize) (hkU : kU.val = k) (hmjU : mjU.val = mj) :
    ∀ (d : Slice (Std.Array Std.U32 3#usize)) (i : Std.Usize), i.val ≤ k →
      d.val.map rxV = (List.range N).map (fun p =>
        if mj ≤ p ∧ p < mj + i.val then wrap96 (D p + cmul (D (p + k)) cr ct)
        else if mj + k ≤ p ∧ p < mj + k + i.val then wrap96 (D (p - k) - cmul (D p) cr ct) else D p) →
      preparation.strict_spectrum.selfadj_fft_loop3_loop0_loop0 d kU mjU r tail i ⦃ res =>
        res.val.map rxV = (List.range N).map (fun p =>
          if mj ≤ p ∧ p < mj + k then wrap96 (D p + cmul (D (p + k)) cr ct)
          else if mj + k ≤ p ∧ p < mj + 2 * k then wrap96 (D (p - k) - cmul (D p) cr ct) else D p) ⦄ := by
  intro d i hi hdv
  unfold preparation.strict_spectrum.selfadj_fft_loop3_loop0_loop0
  apply loop.spec_decr_nat (fun st : Slice (Std.Array Std.U32 3#usize) × Std.Usize => k - st.2.val)
    (fun st => st.2.val ≤ k ∧ st.1.val.map rxV = (List.range N).map (fun p =>
        if mj ≤ p ∧ p < mj + st.2.val then wrap96 (D p + cmul (D (p + k)) cr ct)
        else if mj + k ≤ p ∧ p < mj + k + st.2.val then wrap96 (D (p - k) - cmul (D p) cr ct) else D p))
  · rintro ⟨b, ii⟩ ⟨hii, hbv⟩
    dsimp only at hii hbv ⊢
    have hbl := len_of_map _ _ _ _ hbv
    unfold preparation.strict_spectrum.selfadj_fft_loop3_loop0_loop0.body
    by_cases hik : ii.val < k
    · rw [ite_eq_left (by rw [UScalar.lt_equiv, hkU]; exact hik)]
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨x, hx⟩
      step with mul_public_v x r tail as ⟨xz, hxz⟩
      step as ⟨a1, ha1⟩
      step with rx_sub_v a1 xz as ⟨a2, ha2⟩
      step as ⟨i3, hi3⟩
      step as ⟨d1, hd1⟩
      step as ⟨a3, ha3⟩
      step with rx_add_v a3 xz as ⟨a4, ha4⟩
      step as ⟨s, hs⟩
      step as ⟨i4, hi4⟩
      have hi1v : i1.val = mj + ii.val := by rw [hi1, hmjU]
      have hi2v : i2.val = mj + ii.val + k := by rw [hi2, hi1v, hkU]
      have hi3v : i3.val = mj + ii.val + k := by rw [hi3, hi1v, hkU]
      have ex : rxV x = D (mj + ii.val + k) := by
        rw [hx, val_of_map _ _ _ _ hbv, hi2v, ite_eq_right (by omega), ite_eq_right (by omega)]
      have ea1 : rxV a1 = D (mj + ii.val) := by
        rw [ha1, val_of_map _ _ _ _ hbv, hi1v, ite_eq_right (by omega), ite_eq_right (by omega)]
      have hd1v : d1.val.map rxV = (List.range N).map (fun p =>
          if mj ≤ p ∧ p < mj + ii.val then wrap96 (D p + cmul (D (p + k)) cr ct)
          else if mj + k ≤ p ∧ p < mj + k + (ii.val + 1) then wrap96 (D (p - k) - cmul (D p) cr ct)
          else D p) := by
        rw [hd1, Slice.set_val_eq]
        apply map_set_eq _ _ N _ _ _ _ hbv
        · rw [ha2, hxz, ex, ea1, hr, ht, hi3v, ite_eq_right (by omega), ite_eq_left (by omega),
            show mj + ii.val + k - k = mj + ii.val by omega]
        · rw [hi3v]; omega
        · intro m hm hmi
          rw [hi3v] at hmi
          by_cases h1 : mj ≤ m ∧ m < mj + ii.val
          · rw [ite_eq_left h1, ite_eq_left h1]
          · rw [ite_eq_right h1, ite_eq_right h1]
            by_cases h2 : mj + k ≤ m ∧ m < mj + k + ii.val
            · rw [ite_eq_left h2, ite_eq_left (by omega)]
            · rw [ite_eq_right h2, ite_eq_right (by omega)]
      have ea3 : rxV a3 = D (mj + ii.val) := by
        rw [ha3, val_of_map _ _ _ _ hd1v, hi1v, ite_eq_right (by omega), ite_eq_right (by omega)]
      refine ⟨by omega, ?_, by omega⟩
      rw [hs, Slice.set_val_eq]
      apply map_set_eq _ _ N _ _ _ _ hd1v
      · rw [ha4, hxz, ex, ea3, hr, ht, hi4, hi1v, ite_eq_left (by omega),
          show mj + ii.val + k = mj + ii.val + k by rfl]
      · rw [hi1v]; omega
      · intro m hm hmj
        rw [hi1v] at hmj
        rw [hi4]
        by_cases h1 : mj ≤ m ∧ m < mj + ii.val
        · rw [ite_eq_left h1, ite_eq_left (show mj ≤ m ∧ m < mj + (ii.val + 1) by omega)]
        · rw [ite_eq_right h1, ite_eq_right (show ¬ (mj ≤ m ∧ m < mj + (ii.val + 1)) by omega)]
    · rw [ite_eq_right (by rw [UScalar.lt_equiv, hkU]; exact hik), WP.spec_ok]
      show b.val.map rxV = _
      rw [hbv, show ii.val = k by omega, show mj + k + k = mj + 2 * k by ring]
  · exact ⟨hi, hdv⟩

theorem mergeLevel_in_block (C : Consts) (m k j p : ℕ) (D : ℕ → ℤ) (hk : 0 < k) (hj : j < m)
    (h1 : 2 * k * j ≤ p) (h2 : p < 2 * k * j + 2 * k) :
    mergeLevel C m k D p =
      if p < 2 * k * j + k then wrap96 (D p + cmul (D (p + k)) (C.rnj (m + j)) (C.tail (m + j)))
      else wrap96 (D (p - k) - cmul (D p) (C.rnj (m + j)) (C.tail (m + j))) := by
  have hdiv : p / (2 * k) = j := by
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm]; exact h1
    · rw [Nat.succ_mul, mul_comm]; omega
  have hmod := mod_block k j p hk h1 h2
  have hlt : p < m * (2 * k) := by
    have : 2 * k * j + 2 * k ≤ 2 * k * m := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
    rw [mul_comm]; omega
  simp only [mergeLevel]
  rw [ite_eq_left hlt, hdiv, hmod]
  by_cases h3 : p < 2 * k * j + k
  · rw [ite_eq_left (by omega), ite_eq_left h3]
  · rw [ite_eq_right (by omega), ite_eq_right h3]

/-- The table reads of the merges at indices `lo ≤ i < hi` give the constants of `C`. (A `def`, so
that `step` does not take it for a specification lemma.) -/
def TableReads (C : Consts) (lo hi : ℕ) : Prop :=
  ∀ i : Std.Usize, lo ≤ i.val → i.val < hi →
    (preparation.strict_spectrum.rnj i ⦃ w => rxV w = C.rnj i.val ⦄) ∧
    (Std.Array.index_usize preparation.strict_spectrum.RNJ_TAIL i ⦃ t => t.val = C.tail i.val ⦄)

/-- The blocks of one merge level (`m` blocks of `2k`), with the constants read from the tables. -/
theorem merge_block_triple (N m k : ℕ) (C : Consts) (D : ℕ → ℤ) (hN : N = m * (2 * k)) (hN1 : N ≤ 1024)
    (hk : 0 < k)
    (hRT : TableReads C m (2 * m))

    (mU kU : Std.Usize) (hmU : mU.val = m) (hkU : kU.val = k) :
    ∀ (d : Slice (Std.Array Std.U32 3#usize)) (j : Std.Usize), j.val ≤ m →
      d.val.map rxV = (List.range N).map (fun p => if p < 2 * k * j.val then mergeLevel C m k D p else D p) →
      preparation.strict_spectrum.selfadj_fft_loop3_loop0 d mU kU j ⦃ r =>
        r.val.map rxV = (List.range N).map (mergeLevel C m k D) ⦄ := by
  intro d j hj hdv
  unfold preparation.strict_spectrum.selfadj_fft_loop3_loop0
  apply loop.spec_decr_nat (fun st : Slice (Std.Array Std.U32 3#usize) × Std.Usize => m - st.2.val)
    (fun st => st.2.val ≤ m ∧ st.1.val.map rxV = (List.range N).map
        (fun p => if p < 2 * k * st.2.val then mergeLevel C m k D p else D p))
  · rintro ⟨b, jj⟩ ⟨hjj, hbv⟩
    dsimp only at hjj hbv ⊢
    unfold preparation.strict_spectrum.selfadj_fft_loop3_loop0.body
    by_cases hjm : jj.val < m
    · rw [ite_eq_left (by rw [UScalar.lt_equiv, hmU]; exact hjm)]
      have hb1 : 2 * kU.val ≤ 1024 := by
        rw [hkU]
        calc 2 * k ≤ 2 * k * m := Nat.le_mul_of_pos_right _ (by omega)
          _ = N := by rw [hN]; ring
          _ ≤ 1024 := hN1
      step as ⟨i, hi⟩
      have hb2 : i.val * jj.val ≤ 1024 := by
        calc i.val * jj.val = 2 * k * jj.val := by rw [hi, hkU]
          _ ≤ 2 * k * m := Nat.mul_le_mul_left _ (le_of_lt hjm)
          _ = N := by rw [hN]; ring
          _ ≤ 1024 := hN1
      step as ⟨mj, hmj⟩
      have hm1 : m ≤ 1024 := by
        calc m ≤ m * (2 * k) := Nat.le_mul_of_pos_right _ (by omega)
          _ = N := hN.symm
          _ ≤ 1024 := hN1
      step as ⟨i1, hi1⟩
      have hblk : 2 * k * jj.val + 2 * k ≤ N := by
        rw [hN, ← Nat.mul_succ, mul_comm m]; exact Nat.mul_le_mul_left _ hjm
      have hi1v : i1.val = jj.val + m := by rw [hi1, hmU]
      obtain ⟨hR1, hT1⟩ := hRT i1 (by omega) (by omega)
      step with hR1 as ⟨r, hr⟩
      step with hT1 as ⟨tail, htl⟩
      have hmjv : mj.val = 2 * k * jj.val := by rw [hmj, hi, hkU]
      set E := fun p => if p < 2 * k * jj.val then mergeLevel C m k D p else D p with hE
      step with merge_inner_triple N k (2 * k * jj.val) E (C.rnj (jj.val + m)) (C.tail (jj.val + m)) r tail
        (by rw [hr, hi1v]) (by rw [htl, hi1v]) hblk hN1 kU mj hkU hmjv b 0#usize (by simp) (by
          rw [hbv]; apply List.map_congr_left; intro p _
          rw [ite_eq_right (by simp), ite_eq_right (by simp)]) as ⟨b1, hb1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hb1]
      apply List.map_congr_left
      intro p hp
      rw [List.mem_range] at hp
      rw [hj1, show 2 * k * (jj.val + 1) = 2 * k * jj.val + 2 * k by ring]
      by_cases h1 : p < 2 * k * jj.val
      · split_ifs <;> first | rfl | omega
      · by_cases h2 : p < 2 * k * jj.val + 2 * k
        · rw [mergeLevel_in_block C m k jj.val p D hk hjm (by omega) h2,
            show m + jj.val = jj.val + m by ring]
          split_ifs <;> first | rfl | omega
        · split_ifs <;> first | rfl | omega
    · rw [ite_eq_right (by rw [UScalar.lt_equiv, hmU]; exact hjm), WP.spec_ok]
      show b.val.map rxV = _
      rw [hbv, show jj.val = m by omega]
      apply List.map_congr_left
      intro p hp
      rw [List.mem_range] at hp
      rw [ite_eq_left (by rw [hN] at hp; rw [mul_comm]; exact hp)]
  · exact ⟨hj, hdv⟩

theorem TableReads.mono {C : Consts} {lo hi lo' hi' : ℕ} (h : TableReads C lo hi) (h1 : lo ≤ lo')
    (h2 : hi' ≤ hi) : TableReads C lo' hi' := fun i a b => h i (by omega) (by omega)

/-- The merge levels `m = 2^lv`, `k = 2^(L − lv)` (`lv = 1 … L`): the result is
`mergeUpTo C (L + 2) D₀ L`. -/
theorem merge_levels_triple (L : ℕ) (hL1 : 1 ≤ L) (hL : L ≤ 8) (C : Consts) (D0 : ℕ → ℤ)
    (hRT : TableReads C 2 (2 ^ (L + 1))) :
    ∀ (d : Slice (Std.Array Std.U32 3#usize)) (mU kU : Std.Usize) (lv : ℕ), 1 ≤ lv → lv ≤ L + 1 →
      mU.val = 2 ^ lv → kU.val = (if lv ≤ L then 2 ^ (L - lv) else 0) →
      d.val.map rxV = (List.range (2 ^ (L + 1))).map (mergeUpTo C (L + 2) D0 (lv - 1)) →
      preparation.strict_spectrum.selfadj_fft_loop3 d mU kU ⦃ r =>
        r.val.map rxV = (List.range (2 ^ (L + 1))).map (mergeUpTo C (L + 2) D0 L) ⦄ := by
  intro d mU kU lv hlv1 hlv2 hm hk hdv
  have hN1024 : 2 ^ (L + 1) ≤ 1024 := by
    calc 2 ^ (L + 1) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 1024 := by norm_num
  unfold preparation.strict_spectrum.selfadj_fft_loop3
  apply loop.spec_decr_nat
    (fun st : Slice (Std.Array Std.U32 3#usize) × Std.Usize × Std.Usize => st.2.2.val)
    (fun st => ∃ l, 1 ≤ l ∧ l ≤ L + 1 ∧ st.2.1.val = 2 ^ l ∧
      st.2.2.val = (if l ≤ L then 2 ^ (L - l) else 0) ∧
      st.1.val.map rxV = (List.range (2 ^ (L + 1))).map (mergeUpTo C (L + 2) D0 (l - 1)))
  · rintro ⟨b, mm, kk⟩ ⟨l, hl1, hl2, hml, hkl, hbv⟩
    dsimp only at hml hkl hbv ⊢
    unfold preparation.strict_spectrum.selfadj_fft_loop3.body
    by_cases hlL : l ≤ L
    · rw [ite_eq_left hlL] at hkl
      have hkpos : 0 < 2 ^ (L - l) := by positivity
      rw [ite_eq_left (by rw [gt_iff_lt, UScalar.lt_equiv, hkl]; simp)]
      have hN : 2 ^ (L + 1) = 2 ^ l * (2 * 2 ^ (L - l)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      have hmm : 2 * 2 ^ l ≤ 2 ^ (L + 1) := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hm2 : 2 ≤ 2 ^ l := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl1
      step with merge_block_triple (2 ^ (L + 1)) (2 ^ l) (2 ^ (L - l)) C (mergeUpTo C (L + 2) D0 (l - 1))
        hN hN1024 hkpos (hRT.mono (by omega) hmm) mm kk hml hkl b 0#usize (by simp) (by
          rw [hbv]; apply List.map_congr_left; intro p _; rw [ite_eq_right (by simp)]) as ⟨b1, hb1⟩
      step as ⟨m1, hm1⟩
      step as ⟨k1, hk1⟩
      refine ⟨⟨l + 1, by omega, by omega, by rw [hm1, hml, pow_succ], ?_, ?_⟩, ?_⟩
      · rw [hk1, hkl]
        by_cases h : l + 1 ≤ L
        · rw [ite_eq_left h, show L - l = (L - (l + 1)) + 1 by omega, pow_succ,
            Nat.mul_div_cancel _ (by norm_num)]
        · rw [ite_eq_right h, show L - l = 0 by omega]; norm_num
      · rw [hb1, show l + 1 - 1 = (l - 1) + 1 by omega]
        apply List.map_congr_left
        intro p _
        simp only [mergeUpTo]
        rw [show l - 1 + 1 = l by omega, show L + 2 - 2 - l = L - l by omega]
      · rw [hk1, hkl]; omega
    · rw [ite_eq_right hlL] at hkl
      have hlL1 : l = L + 1 := by omega
      rw [ite_eq_right (by rw [gt_iff_lt, UScalar.lt_equiv, hkl]; simp), WP.spec_ok]
      show b.val.map rxV = _
      rw [hbv, hlL1, show L + 1 - 1 = L by omega]
  · exact ⟨lv, hlv1, hlv2, hm, hk, hdv⟩

/-! ### The transform -/

/-- The `i32` words of a slice as a function. -/
def readI32 (s : Slice Std.I32) : ℕ → ℤ := fun i => (s.val.getD i 0#i32).val

theorem map_readI32 (s : Slice Std.I32) (N : ℕ) (h : s.length = N) :
    s.val.map (·.val) = (List.range N).map (readI32 s) := by
  apply List.ext_getElem (by simp [← h, Slice.length])
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range, readI32]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1), Option.getD_some]

theorem map_rxV_self (d : Slice (Std.Array Std.U32 3#usize)) (N : ℕ) (h : d.length = N) :
    d.val.map rxV = (List.range N).map (fun p => rxV (d.val.getD p (Std.Array.repeat 3#usize 0#u32))) := by
  apply List.ext_getElem (by simp [← h, Slice.length])
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1), Option.getD_some]

/-- `selfadj_fft(d, a)` for `n = 2^(L+2) ∈ {512, 1024}` (`a` and `d` of length `n/2`) computes
`Spec.SelfAdjoint.fftSelfAdj C (L + 2)` of the words of `a` (`|a_i| ≤ 16822`), for constants `C`
read from the tables. -/
theorem selfadj_fft_triple (L : ℕ) (hL : L = 7 ∨ L = 8) (C : Consts) (hRT : TableReads C 2 (2 ^ (L + 1)))
    (hsq : rxV preparation.strict_spectrum.SQRT2 = C.sqrt2)
    (hsqt : preparation.strict_spectrum.SQRT2_TAIL.val = C.sqrt2Tail)
    (d : Slice (Std.Array Std.U32 3#usize)) (a : Slice Std.I32) (hd : d.length = 2 ^ (L + 1))
    (ha : a.length = 2 ^ (L + 1)) (hab : ∀ p, |readI32 a p| ≤ 16822) :
    preparation.strict_spectrum.selfadj_fft d a ⦃ d3 _a1 =>
      d3.val.map rxV = (List.range (2 ^ (L + 1))).map (fftSelfAdj C (L + 2) (readI32 a)) ⦄ := by
  have hL8 : L ≤ 8 := by omega
  have hL1 : 1 ≤ L := by omega
  have hn : (Slice.len a).val = 2 ^ (L + 1) := by rw [Slice.len_val]; exact ha
  have h2n : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ']
  have hqn512 : 2 ^ L ≤ 512 := by
    calc 2 ^ L ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 512 := by norm_num
  unfold preparation.strict_spectrum.selfadj_fft
  step as ⟨qn, hqn⟩
  have hqnv : qn.val = 2 ^ L := by rw [hqn, hn, h2n, Nat.mul_div_cancel_left _ (by norm_num)]
  step with split_levels_triple L hL8 (readI32 a) hab (Slice.len a) qn hn hqnv a 1#usize 0 (by simp)
    (by omega) (by simp only [splitUpTo]; exact map_readI32 a _ ha) as ⟨a1, ha1⟩
  set S := splitUpTo (2 ^ (L + 1)) (readI32 a) L with hS
  step with conv_triple (2 ^ (L + 1)) (by omega) a1 S ha1
    (fun p => rxV (d.val.getD p (Std.Array.repeat 3#usize 0#u32))) (Slice.len a) hn d 0#usize (by simp)
    (by rw [map_rxV_self d _ hd]; apply List.map_congr_left; intro p _; rw [ite_eq_right (by simp)]) as ⟨d1, hd1⟩
  step with sqrt2_triple (2 ^ L) hqn512 (fun p => S p * 2 ^ 64) C.sqrt2 C.sqrt2Tail hsq hsqt qn hqnv d1 0#usize
    (by simp) (by
      rw [← h2n, hd1]; apply List.map_congr_left; intro p _
      rw [ite_eq_right (by simp), ite_eq_right (by simp)]) as ⟨d2, hd2⟩
  step as ⟨k, hk⟩
  have hkv : k.val = if 1 ≤ L then 2 ^ (L - 1) else 0 := by
    rw [hk, hqnv, ite_eq_left hL1, show L = (L - 1) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    simp
  have h2u : (2#usize : Std.Usize).val = 2 ^ 1 := rfl
  have hinit : d2.val.map rxV = (List.range (2 ^ (L + 1))).map (mergeUpTo C (L + 2) (mergeSqrt2 C (2 ^ L) S) (1 - 1)) := by
    rw [h2n, hd2]; apply List.map_congr_left; intro p _
    simp only [Nat.sub_self, mergeUpTo, mergeSqrt2, hS]
  step with merge_levels_triple L hL1 hL8 C (mergeSqrt2 C (2 ^ L) S) hRT d2 2#usize k 1 le_rfl (by omega)
    h2u hkv hinit as ⟨d3, hd3⟩
  rw [hd3]
  apply List.map_congr_left
  intro p _
  simp only [fftSelfAdj]
  rw [show L + 2 - 2 = L by omega, show L + 2 - 1 = L + 1 by omega]

end FalconQ64.Refine.SelfAdjoint
