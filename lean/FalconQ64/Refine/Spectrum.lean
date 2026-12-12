/-
Refinement of
`preparation::strict_spectrum` against `Spec/Spectrum.lean`, the kernel run of the
twiddle-table check, and the root contract of `evaluate` on keys of the domain.

Rust: `preparation/strict_spectrum.rs` (extracted in `Generated/Funs`: `mul_twiddle`,
`q64_twiddles`, `TWIDDLE64`, `join_layer`, `first_rotation`, `four_coefficients`,
`eight_coefficients`, `fft_to`, `bad_gram`, `rnj`, `evaluate`; `select_mask` of `lib.rs`);
`root_reciprocal` and `round_root` are refined in `Refine/NewtonRoot.lean`, `selfadj_fft` in
`Refine/SelfAdjoint.lean`.
Paper: `preparation.tex` §`sec:root-evaluation`; Theorem `thm:admission` (`implementation.tex`) for the root part.

Range hypotheses: the transforms of any `i8`/`i32` input stay below `3^8 (2^66 · 2^31 + 1) < 2^110`
per word (`Math.Spectrum.fftTo_abs_le`), so no `i128` operation of the complex FFT overflows; the
Newton root division accepts every `i128` cross word and every admitted diagonal word.
`evaluate_spec` needs `|gram_i| ≤ 16822` (`hgb`): pass 1 of `selfadj_fft` uses checked `i32`
additions.
-/
import FalconQ64.Generated.Funs
import FalconQ64.Spec.Spectrum
import FalconQ64.Cert.Twiddle
import FalconQ64.Math.Spectrum
import FalconQ64.Refine.Twiddle126
import FalconQ64.Refine.NewtonRoot
import FalconQ64.Refine.Scalar
import FalconQ64.Refine.SelfAdjoint

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.Spectrum

open falcon_scalar FalconQ64.Spec FalconQ64.Spec.Spectrum FalconQ64.Cert.Twiddle
open FalconQ64.Spec.KeyDomain

set_option maxHeartbeats 4000000

/-! ### The concrete table and its certificate -/

/-- `TWIDDLE126[i][c]` as an integer (word `2 i + c` of the packed literal). -/
def twiddleTable : Table126 := fun i c => (preparation.strict_spectrum.TWIDDLE126_word (2 * i + c)).val

/-- `tableRowOk` on rows 1-511 of the extracted table, in eight kernel calls. -/
theorem table_rows_ok_0 : tableRowsOk twiddleTable 1 64 = true := by decide +kernel
theorem table_rows_ok_1 : tableRowsOk twiddleTable 65 64 = true := by decide +kernel
theorem table_rows_ok_2 : tableRowsOk twiddleTable 129 64 = true := by decide +kernel
theorem table_rows_ok_3 : tableRowsOk twiddleTable 193 64 = true := by decide +kernel
theorem table_rows_ok_4 : tableRowsOk twiddleTable 257 64 = true := by decide +kernel
theorem table_rows_ok_5 : tableRowsOk twiddleTable 321 64 = true := by decide +kernel
theorem table_rows_ok_6 : tableRowsOk twiddleTable 385 64 = true := by decide +kernel
theorem table_rows_ok_7 : tableRowsOk twiddleTable 449 63 = true := by decide +kernel

theorem tableRowsOk_add (T : Table126) (s a b : ℕ) :
    tableRowsOk T s (a + b) = (tableRowsOk T s a && tableRowsOk T (s + a) b) := by
  induction a generalizing s with
  | zero => simp [tableRowsOk]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [tableRowsOk, ih (s + 1), Bool.and_assoc]
    rw [show s + 1 + a = s + (a + 1) by omega]

/-- The extracted table is certified (rule 7): `Cert.Twiddle.tableCheck_sound` on the eight
kernel checks above. -/
theorem twiddleTable_close : TwiddleClose twiddleTable := by
  apply tableCheck_sound
  rw [show (511 : ℕ) = 64 + (64 + (64 + (64 + (64 + (64 + (64 + 63)))))) by norm_num,
    tableRowsOk_add, table_rows_ok_0, Bool.true_and, show 1 + 64 = 65 by norm_num,
    tableRowsOk_add, table_rows_ok_1, Bool.true_and, show 65 + 64 = 129 by norm_num,
    tableRowsOk_add, table_rows_ok_2, Bool.true_and, show 129 + 64 = 193 by norm_num,
    tableRowsOk_add, table_rows_ok_3, Bool.true_and, show 193 + 64 = 257 by norm_num,
    tableRowsOk_add, table_rows_ok_4, Bool.true_and, show 257 + 64 = 321 by norm_num,
    tableRowsOk_add, table_rows_ok_5, Bool.true_and, show 321 + 64 = 385 by norm_num,
    tableRowsOk_add, table_rows_ok_6, Bool.true_and, show 385 + 64 = 449 by norm_num, table_rows_ok_7]

/-- `TWIDDLE64` evaluates to the table of `tw64 twiddleTable`. -/
abbrev Tbl64 := Std.Array (Std.Array Std.I128 2#usize) 512#usize

def tblGet (tbl : Tbl64) (i c : ℕ) : ℤ :=
  ((tbl.val.getD i (Array.repeat 2#usize 0#i128)).val.getD c 0#i128).val

theorem word_upper (i c : ℕ) (hi : i < 512) (hc : c < 2) :
    (preparation.strict_spectrum.TWIDDLE126_word (2 * i + c)).val ≤ 2 ^ 126 := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · interval_cases c <;> decide +kernel
  · obtain ⟨a, b, c', d⟩ := twiddleTable_close i hpos hi
    have : (twiddleTable i c : ℝ) ≤ 2 ^ 126 := by
      interval_cases c
      · have := Real.cos_le_one (Real.pi * twiddleNum i / 1024); nlinarith
      · have := Real.sin_le_one (Real.pi * twiddleNum i / 1024); nlinarith
    exact_mod_cast this

theorem table126_entry (i c : ℕ) (hi : i < 512) (hc : c < 2) :
    ∀ h1 h2, (FalconQ64.Refine.TWIDDLE126_table.val[i]'h1).val[c]'h2 =
      preparation.strict_spectrum.TWIDDLE126_word (2 * i + c) := by
  intro h1 h2
  obtain ⟨_, _, h⟩ := FalconQ64.Refine.TWIDDLE126_table_get i c hi hc
  exact h

theorem q64_body_triple (table : Tbl64) (i : Std.Usize) (hi : i.val ≤ 512)
    (hinv : ∀ k < i.val, ∀ c < 2, tblGet table k c = tw64 twiddleTable k c) :
    preparation.strict_spectrum.q64_twiddles_loop.body table i ⦃ r =>
      match r with
      | .done y => ∀ k < 512, ∀ c < 2, tblGet y k c = tw64 twiddleTable k c
      | .cont x' => (x'.2.val ≤ 512 ∧ ∀ k < x'.2.val, ∀ c < 2, tblGet x'.1 k c = tw64 twiddleTable k c) ∧
          512 - x'.2.val < 512 - i.val ⦄ := by
  unfold preparation.strict_spectrum.q64_twiddles_loop.body
  simp only [lift, bind_ok, FalconQ64.Refine.TWIDDLE126_eq]
  have hlen : (Array.to_slice table).len.val = 512 := by simp
  split
  · rename_i h
    have hi5 : i.val < 512 := by scalar_tac
    have hb0 := word_upper i.val 0 hi5 (by norm_num)
    have hb1 := word_upper i.val 1 hi5 (by norm_num)
    have e0 := table126_entry i.val 0 hi5 (by norm_num)
    have e1 := table126_entry i.val 1 hi5 (by norm_num)
    have hi3 : (1 : ℤ) <<< 61 = 2 ^ 61 := by decide
    step*
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    intro k hk c hc
    have hi3v : i3.val = 2 ^ 61 := by
      rw [i3_post, hi3]; norm_num [Int.bmod_def, I128.size, I128.numBits]
    have h5 : i5.val = tw64 twiddleTable i.val 0 := by
      rw [i5_post, i4_post, i2_post, a1_post, e0, hi3v, Int.shiftRight_eq_div_pow]
      simp only [Nat.cast_pow, Nat.cast_ofNat]; rfl
    have h8 : i8.val = tw64 twiddleTable i.val 1 := by
      rw [i8_post, i7_post, i6_post, a4_post, e1, hi3v, Int.shiftRight_eq_div_pow]
      simp only [Nat.cast_pow, Nat.cast_ofNat]; rfl
    subst index_mut_back1_post a6_post a5_post index_mut_back_post a3_post a2_post
    unfold tblGet
    simp only [Std.Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set]
    by_cases hik : i.val = k
    · subst hik
      have hl : i.val < (table.val).length := by simp; omega
      simp only [if_true, List.length_set, hl, Option.getD_some, List.getElem_set_self,
        Std.Array.set_val_eq]
      interval_cases c
      · simp [List.getElem?_set, h5]
      · simp [List.getElem?_set, h8]
    · simp only [hik, if_false]
      have := hinv k (by omega) c hc
      unfold tblGet at this
      simpa [List.getD_eq_getElem?_getD] using this
  · rename_i h
    simp only [WP.spec_ok]
    have : i.val = 512 := by scalar_tac
    rw [this] at hinv
    exact hinv

theorem TWIDDLE64_triple : preparation.strict_spectrum.TWIDDLE64 ⦃ tbl =>
    ∀ k < 512, ∀ c < 2, tblGet tbl k c = tw64 twiddleTable k c ⦄ := by
  unfold preparation.strict_spectrum.TWIDDLE64 preparation.strict_spectrum.q64_twiddles
    preparation.strict_spectrum.q64_twiddles_loop
  apply loop.spec_decr_nat (fun x => 512 - x.2.val)
    (fun x => x.2.val ≤ 512 ∧ ∀ k < x.2.val, ∀ c < 2, tblGet x.1 k c = tw64 twiddleTable k c)
  · rintro ⟨tb, i⟩ ⟨h1, h2⟩
    dsimp only
    refine WP.spec_mono (q64_body_triple tb i h1 h2) ?_
    intro r hr; cases r <;> exact hr
  · refine ⟨by simp, ?_⟩
    intro k hk; simp at hk

noncomputable def tbl64 : Tbl64 := Classical.choose (FalconQ64.Refine.exists_ok_of_spec TWIDDLE64_triple)

theorem TWIDDLE64_eq : preparation.strict_spectrum.TWIDDLE64 = ok tbl64 :=
  (Classical.choose_spec (FalconQ64.Refine.exists_ok_of_spec TWIDDLE64_triple)).1

theorem tbl64_get (k c : ℕ) (hk : k < 512) (hc : c < 2) : tblGet tbl64 k c = tw64 twiddleTable k c :=
  (Classical.choose_spec (FalconQ64.Refine.exists_ok_of_spec TWIDDLE64_triple)).2 k hk c hc

theorem tbl64_getElem (k c : ℕ) (hk : k < 512) (hc : c < 2) :
    ∀ h1 h2, ((tbl64.val[k]'h1).val[c]'h2).val = tw64 twiddleTable k c := by
  intro h1 h2
  rw [← tbl64_get k c hk hc]
  unfold tblGet
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
    List.getElem?_eq_getElem h2]

/-! ### Word operations -/

theorem i128_hcast64_val (x : Std.I128) : (IScalar.hcast UScalarTy.U64 x).val = asUnsigned 64 x.val := by
  rw [IScalar.hcast_val_eq]; unfold asUnsigned; simp [UScalarTy.U64_numBits_eq]

theorem i128_hcast128_val (x : Std.I128) : (IScalar.hcast UScalarTy.U128 x).val = asUnsigned 128 x.val := by
  rw [IScalar.hcast_val_eq]; unfold asUnsigned; simp [UScalarTy.U128_numBits_eq]

@[step]
theorem ss_limb_product_triple (a b : Std.U64) :
    preparation.strict_spectrum.limb_product a b ⦃ r => r.val = a.val * b.val ⦄ := by
  unfold preparation.strict_spectrum.limb_product
  simp only [lift]
  step as ⟨r, hr⟩
  rw [hr]; simp only [core.convert.num.FromU128U64.from_val_eq]

@[step]
theorem i128_from_u64_triple (x : Std.U64) :
    I128.Insts.CoreConvertFromU64.from x ⦃ r => r.val = x.val ⦄ := by
  exact NewtonRoot.nr_i128_from_u64_triple x

theorem i128_and_mask (x m : Std.I128) (hm : m.val = 0 ∨ m.val = -1) :
    (x &&& m).val = if m.val = 0 then 0 else x.val := by
  have e : (x &&& m).val = (x.bv &&& m.bv).toInt := rfl
  rw [e]
  rcases hm with h | h
  · have hb : m.bv = 0 := by
      apply BitVec.eq_of_toInt_eq; rw [show m.bv.toInt = m.val from rfl, h]; rfl
    rw [if_pos h, hb]; simp
  · have hb : m.bv = BitVec.allOnes _ := by
      apply BitVec.eq_of_toInt_eq; rw [show m.bv.toInt = m.val from rfl, h]; decide
    rw [if_neg (by rw [h]; norm_num), hb, BitVec.and_allOnes]; rfl

theorem i128_fromBool_val (b : Bool) : (core.convert.num.FromI128Bool.from b).val = b.toNat := by
  cases b <;> rfl

/-- The floor part of `mul_twiddle`: `⌊v L / 2^64⌋` lies between `0` and `v`. -/
theorem mt_floor_range (v : ℤ) (L : ℕ) (hL : L < 2 ^ 64) :
    v / 2 ^ 64 * (L : ℤ) + (((v % 2 ^ 64).toNat * L / 2 ^ 64 : ℕ) : ℤ) = v * L / 2 ^ 64 ∧
    (0 ≤ v → 0 ≤ v * L / 2 ^ 64 ∧ v * L / 2 ^ 64 ≤ v) ∧
    (v < 0 → v ≤ v * L / 2 ^ 64 ∧ v * L / 2 ^ 64 ≤ 0) := by
  have hm0 : 0 ≤ v % 2 ^ 64 := Int.emod_nonneg _ (by norm_num)
  have hdec : v = 2 ^ 64 * (v / 2 ^ 64) + v % 2 ^ 64 := (Int.mul_ediv_add_emod v (2 ^ 64)).symm
  refine ⟨?_, ?_, ?_⟩
  · have e1 : ((((v % 2 ^ 64).toNat * L / 2 ^ 64 : ℕ)) : ℤ) = (v % 2 ^ 64) * L / 2 ^ 64 := by
      rw [Int.natCast_div, Nat.cast_mul, Int.toNat_of_nonneg hm0]; norm_num
    rw [e1]
    conv_rhs => rw [hdec]
    rw [show (2 ^ 64 * (v / 2 ^ 64) + v % 2 ^ 64) * (L : ℤ)
        = v % 2 ^ 64 * L + 2 ^ 64 * (v / 2 ^ 64 * L) by ring]
    rw [Int.add_mul_ediv_left _ _ (by norm_num)]
    ring
  · intro hv
    have hL0 : (0 : ℤ) ≤ L := by positivity
    have hL1 : (L : ℤ) < 2 ^ 64 := by exact_mod_cast hL
    constructor
    · exact Int.ediv_nonneg (mul_nonneg hv hL0) (by norm_num)
    · apply Int.ediv_le_of_le_mul (by norm_num)
      nlinarith
  · intro hv
    have hL0 : (0 : ℤ) ≤ L := by positivity
    have hL1 : (L : ℤ) < 2 ^ 64 := by exact_mod_cast hL
    constructor
    · apply Int.le_ediv_of_mul_le (by norm_num)
      nlinarith
    · apply Int.ediv_nonpos_of_nonpos_of_neg (by nlinarith) (by norm_num)

theorem mul_twiddle_triple (value twiddle : Std.I128) (h1 : -2 ^ 126 < value.val)
    (h2 : value.val < 2 ^ 126) :
    preparation.strict_spectrum.mul_twiddle value twiddle ⦃ r =>
      r.val = mulTwiddle value.val twiddle.val ⦄ := by
  unfold preparation.strict_spectrum.mul_twiddle
  simp only [lift, preparation.arith.round_up]
  have hL := (IScalar.hcast UScalarTy.U64 twiddle).hBounds
  have hB := (IScalar.hcast UScalarTy.U64 value).hBounds
  simp only [UScalarTy.U64_numBits_eq] at hL hB
  rw [i128_hcast64_val] at hL hB
  obtain ⟨hS, hpos, hneg⟩ := mt_floor_range value.val _ hL
  have hA1 : -2 ^ 62 ≤ value.val / 2 ^ 64 := by
    apply Int.le_ediv_of_mul_le (by norm_num); linarith
  have hA2 : value.val / 2 ^ 64 < 2 ^ 62 := by
    apply Int.ediv_lt_of_lt_mul (by norm_num); linarith
  have hL0 : (0 : ℤ) ≤ (asUnsigned 64 twiddle.val : ℤ) := by positivity
  have hL1 : ((asUnsigned 64 twiddle.val : ℕ) : ℤ) < 2 ^ 64 := by exact_mod_cast hL
  have hP1 : -2 ^ 126 ≤ value.val / 2 ^ 64 * (asUnsigned 64 twiddle.val : ℤ) := by nlinarith
  have hP2 : value.val / 2 ^ 64 * (asUnsigned 64 twiddle.val : ℤ) < 2 ^ 126 := by nlinarith
  have hT : twiddle.val >>> 127 = 0 ∨ twiddle.val >>> 127 = -1 := by
    have := twiddle.hBounds
    rw [Int.shiftRight_eq_div_pow]
    simp only [IScalarTy.I128_numBits_eq] at this
    norm_num at this ⊢
    omega
  set L := asUnsigned 64 twiddle.val with hLdef
  set S := value.val * (L : ℤ) / 2 ^ 64 with hSdef
  have hSv : |S| ≤ |value.val| := by
    rcases le_or_gt 0 value.val with hv | hv
    · obtain ⟨a, b⟩ := hpos hv; rw [abs_of_nonneg a, abs_of_nonneg hv]; exact b
    · obtain ⟨a, b⟩ := hneg hv; rw [abs_of_nonpos b, abs_of_neg hv]; linarith
  have hvabs : |value.val| < 2 ^ 126 := abs_lt.2 ⟨h1, h2⟩
  step as ⟨product, hprod⟩
  step as ⟨i1, hi1, _⟩
  step as ⟨i2, hi2⟩
  rw [Int.shiftRight_eq_div_pow] at hi1; simp only [Nat.cast_pow, Nat.cast_ofNat] at hi1
  simp only [i128_hcast64_val, ← hLdef] at hi2 hprod
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4, _⟩
  rw [Nat.shiftRight_eq_div_pow] at hi4
  have he4 : (UScalar.hcast IScalarTy.I128 i4).val = ((asUnsigned 64 value.val * L / 2 ^ 64 : ℕ) : ℤ) := by
    rw [NewtonRoot.sp_hcast_i128_val, hi4, hprod]
    apply Math.asSigned128_of_lt
    have : asUnsigned 64 value.val * L < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hB hL
    have := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).2 this
    omega
  have hi6v : i3.val + (UScalar.hcast IScalarTy.I128 i4).val = S := by
    rw [hi3, hi1, hi2, he4, ← hS]; rfl
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7, _⟩
  have hand := i128_and_mask value i7 (by rw [hi7]; exact hT)
  have hfl : i6.val - (value &&& i7).val = S - (if twiddle.val < 0 then value.val else 0) := by
    rw [hand, hi6, hi6v, hi7]
    congr 1
    have := twiddle.hBounds
    simp only [IScalarTy.I128_numBits_eq] at this
    rw [Int.shiftRight_eq_div_pow]
    by_cases ht : twiddle.val < 0
    · rw [if_pos ht, if_neg]; norm_num at this ⊢; omega
    · rw [if_neg ht, if_pos]; norm_num at this ⊢; omega
  have hflb : |S - (if twiddle.val < 0 then value.val else 0)| < 2 ^ 126 := by
    split_ifs
    · rcases le_or_gt 0 value.val with hv | hv
      · obtain ⟨a, b⟩ := hpos hv; rw [abs_lt]; constructor <;> linarith
      · obtain ⟨a, b⟩ := hneg hv; rw [abs_lt]; constructor <;> linarith
    · rw [sub_zero]; linarith
  step as ⟨floor, hfloor⟩
  step as ⟨half, hhalf, _⟩
  have hbit := i128_fromBool_val (decide (UScalar.cast UScalarTy.U64 product > half) ||
            decide (UScalar.cast UScalarTy.U64 product = half) && decide ¬false = true)
  have hbit1 : (decide (UScalar.cast UScalarTy.U64 product > half) ||
            decide (UScalar.cast UScalarTy.U64 product = half) && decide ¬false = true).toNat ≤ 1 := by
    apply Bool.toNat_le
  have hfb := abs_lt.1 hflb
  rw [← hfl, ← hfloor] at hfb
  have hbit2 : (0 : ℤ) ≤ (core.convert.num.FromI128Bool.from
      (decide (UScalar.cast UScalarTy.U64 product > half) ||
            decide (UScalar.cast UScalarTy.U64 product = half) && decide ¬false = true)).val ∧
      (core.convert.num.FromI128Bool.from
      (decide (UScalar.cast UScalarTy.U64 product > half) ||
            decide (UScalar.cast UScalarTy.U64 product = half) && decide ¬false = true)).val ≤ 1 := by
    rw [hbit]; omega
  step as ⟨r, hr⟩
  rw [hr, hbit, hfloor, hfl, ← hS]
  have hc : (UScalar.cast UScalarTy.U64 product).val = asUnsigned 64 value.val * L % 2 ^ 64 := by
    rw [NewtonRoot.sp_u64_cast_val, hprod]
  have hh : half.val = 2 ^ 63 := by rw [hhalf]; simp [Nat.shiftLeft_eq, U64.size, U64.numBits]
  have e1 : decide (UScalar.cast UScalarTy.U64 product > half) =
      decide (asUnsigned 64 value.val * L % 2 ^ 64 > 2 ^ 63) := by
    rw [← hc, ← hh]; exact decide_eq_decide.mpr (UScalar.lt_equiv _ _)
  have e2 : decide (UScalar.cast UScalarTy.U64 product = half) =
      decide (asUnsigned 64 value.val * L % 2 ^ 64 = 2 ^ 63) := by
    rw [← hc, ← hh]; exact decide_eq_decide.mpr (UScalar.eq_equiv _ _)
  rw [e1, e2]
  unfold mulTwiddle
  simp only [limbProduct, InvSqrt.roundUp, ← hLdef]
  rfl

theorem shl_val (a : ℤ) (h : |a| < 2 ^ 63) : (a <<< 64).bmod I128.size = a * 2 ^ 64 := by
  rw [Int.shiftLeft_eq, show I128.size = 2 ^ 128 by simp [I128.size, I128.numBits]]
  rw [abs_lt] at h
  rw [Int.bmod_def]; norm_num at h ⊢; split_ifs <;> omega

theorem first_rotation_triple (a x b y : Std.I128)
    (ha : |a.val| ≤ 2 ^ 31) (hx : |x.val| ≤ 2 ^ 31) (hb : |b.val| ≤ 2 ^ 31) (hy : |y.val| ≤ 2 ^ 31) :
    preparation.strict_spectrum.first_rotation a x b y ⦃ r =>
      r.val.map (·.val) =
        [(firstRotation twiddleTable a.val x.val b.val y.val).1.1,
         (firstRotation twiddleTable a.val x.val b.val y.val).1.2,
         (firstRotation twiddleTable a.val x.val b.val y.val).2.1,
         (firstRotation twiddleTable a.val x.val b.val y.val).2.2] ⦄ := by
  unfold preparation.strict_spectrum.first_rotation
  simp only [TWIDDLE64_eq, bind_ok]
  have ht := tbl64_getElem 1 0 (by norm_num) (by norm_num)
  have htb := Math.Spectrum.tw64_abs_le twiddleTable twiddleTable_close 1 0 le_rfl (by norm_num) (by norm_num)
  have ha' := abs_le.1 ha
  have hx' := abs_le.1 hx
  have hb' := abs_le.1 hb
  have hy' := abs_le.1 hy
  have hsa : shl64 a.val = a.val * 2 ^ 64 := Math.Spectrum.shl64_eq _ (by linarith)
  have hsb : shl64 b.val = b.val * 2 ^ 64 := Math.Spectrum.shl64_eq _ (by linarith)
  have hre : |tw64 twiddleTable 1 0 * (x.val - y.val)| ≤ 2 ^ 96 := by
    rw [abs_mul]
    have : |x.val - y.val| ≤ 2 ^ 32 := by rw [abs_le]; constructor <;> linarith
    calc |tw64 twiddleTable 1 0| * |x.val - y.val| ≤ 2 ^ 64 * 2 ^ 32 :=
          mul_le_mul htb this (abs_nonneg _) (by norm_num)
      _ = 2 ^ 96 := by norm_num
  have him : |tw64 twiddleTable 1 0 * (x.val + y.val)| ≤ 2 ^ 96 := by
    rw [abs_mul]
    have : |x.val + y.val| ≤ 2 ^ 32 := by rw [abs_le]; constructor <;> linarith
    calc |tw64 twiddleTable 1 0| * |x.val + y.val| ≤ 2 ^ 64 * 2 ^ 32 :=
          mul_le_mul htb this (abs_nonneg _) (by norm_num)
      _ = 2 ^ 96 := by norm_num
  have hre' := abs_le.1 hre
  have him' := abs_le.1 him
  step as ⟨a2, ha2⟩
  step as ⟨t, ht2⟩
  have htv : t.val = tw64 twiddleTable 1 0 := by rw [ht2, ha2, ht]
  step as ⟨a3, ha3, _⟩
  step as ⟨b1, hb1, _⟩
  rw [shl_val _ (by rw [abs_lt]; constructor <;> linarith)] at ha3 hb1
  step as ⟨i, hi⟩
  rw [← htv, ← hi] at hre'
  step as ⟨re, hre2⟩
  step as ⟨i1, hi1⟩
  rw [← htv, ← hi1] at him'
  step as ⟨im, him2⟩
  step*
  simp only [Array.make_val, List.map_cons, List.map_nil, firstRotation, hsa, hsb, i2_post, i3_post, i4_post, i5_post, ha3, hb1, hre2, him2, htv, hi, hi1]

-- reused from FalconQ64/Refine/TreeNode.lean:leading_zeros_val (adapted: copied, that module is not imported here)
/-! ### Slots, layers, transform (one complex lane, `Slot = [i128; 2]`) -/

abbrev Slot := Std.Array Std.I128 2#usize

/-- Entry `col` of a slot, as an integer (zero past the end). -/
def ent (a : Slot) (col : ℕ) : ℤ := (a.val.getD col 0#i128).val

/-- The lane of a slice of slots. -/
def laneOf (s : Slice Slot) : List Lane := s.val.map fun a => (ent a 0, ent a 1)

def readI32 (s : Slice Std.I32) : ℕ → ℤ := fun i => (s.val.getD i 0#i32).val

theorem getElem_eq_getD' {α : Type} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l[i] = l.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem laneOf_length (s : Slice Slot) : (laneOf s).length = s.length := by
  simp [laneOf, Slice.length]

theorem laneOf_getD (s : Slice Slot) (j : ℕ) (hj : j < s.val.length) :
    (laneOf s).getD j (0, 0) = (ent (s.val[j]'hj) 0, ent (s.val[j]'hj) 1) := by
  unfold laneOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
    Option.getD_some]

theorem ent_make (x y : Std.I128) (h : [x, y].length = (2#usize).val) :
    ent (Std.Array.make 2#usize [x, y] h) 0 = x.val ∧ ent (Std.Array.make 2#usize [x, y] h) 1 = y.val := by
  simp [ent, Std.Array.make]

theorem laneOf_set (o : Slice Slot) (r : Std.Usize) (x : Slot) (r' : ℕ) :
    (laneOf (o.set r x)).getD r' (0, 0) =
      if r' = r.val ∧ r.val < o.val.length then (ent x 0, ent x 1) else (laneOf o).getD r' (0, 0) := by
  unfold laneOf
  rw [Slice.set_val_eq]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_set]
  by_cases h1 : r.val = r'
  · subst h1
    by_cases h2 : r.val < o.val.length
    · simp [h2]
    · simp [h2, List.getElem?_eq_none (by omega : o.val.length ≤ r.val)]
  · simp [h1, Ne.symm h1]

theorem ent_bound (a : Slot) (B : ℤ) (h : ∀ x ∈ a.val, |x.val| < B) (hB : 0 < B) (col : ℕ) :
    |ent a col| < B := by
  unfold ent
  rw [List.getD_eq_getElem?_getD]
  cases hc : a.val[col]? with
  | none => simpa using hB
  | some x => exact h x (List.mem_of_getElem? hc)

theorem mt_le (v t : ℤ) (h1 : -2 ^ 64 ≤ t) (h2 : t < 2 ^ 64) : |mulTwiddle v t| ≤ |v| :=
  Math.Spectrum.mulTwiddle_abs_le v t h1 h2

/-- The butterfly of output pair `i` of a join layer with `h` pairs. -/
def bf (scratch : Slice Slot) (h i : ℕ) : Lane × Lane :=
  butterfly twiddleTable (h + i) ((laneOf scratch).getD i (0, 0)) ((laneOf scratch).getD (h + i) (0, 0))

set_option maxHeartbeats 8000000 in
theorem join_body_triple (scratch : Slice Slot) (half : Std.Usize) (e : ℕ) (he1 : 1 ≤ e) (he2 : e ≤ 8)
    (hhalf : half.val = 2 ^ e) (hlen : scratch.length = 2 * 2 ^ e) (L : ℕ) (hL : L = 2 * 2 ^ e)
    (hb : ∀ s ∈ scratch.val, ∀ x ∈ s.val, |x.val| < 2 ^ 124)
    (output : Slice Slot) (j : Std.Usize)
    (hinv : j.val ≤ half.val ∧ output.length = L ∧ ∀ i < j.val,
      (laneOf output).getD (2 * i) (0, 0) = (bf scratch half.val i).1 ∧
      (laneOf output).getD (2 * i + 1) (0, 0) = (bf scratch half.val i).2) :
    preparation.strict_spectrum.join_layer_loop.body scratch half output j ⦃ r =>
      match r with
      | .done y => y.length = L ∧ ∀ i < half.val,
          (laneOf y).getD (2 * i) (0, 0) = (bf scratch half.val i).1 ∧
          (laneOf y).getD (2 * i + 1) (0, 0) = (bf scratch half.val i).2
      | .cont x => (x.2.val ≤ half.val ∧ x.1.length = L ∧ ∀ i < x.2.val,
          (laneOf x.1).getD (2 * i) (0, 0) = (bf scratch half.val i).1 ∧
          (laneOf x.1).getD (2 * i + 1) (0, 0) = (bf scratch half.val i).2) ∧
          half.val - x.2.val < half.val - j.val ⦄ := by
  obtain ⟨hjh, hol, hvals⟩ := hinv
  have hpow : 2 ^ e ≤ 256 := by
    calc 2 ^ e ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) he2
      _ = 256 := by norm_num
  have hpow1 : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he1
  unfold preparation.strict_spectrum.join_layer_loop.body
  simp only [TWIDDLE64_eq, bind_ok]
  split
  · rename_i hj
    have hjv : j.val < half.val := by scalar_tac
    have hidx : half.val + j.val < 512 := by omega
    have hcb := Math.Spectrum.tw64_abs_le twiddleTable twiddleTable_close (half.val + j.val) 0 (by omega) hidx (by norm_num)
    have hsb := Math.Spectrum.tw64_abs_le twiddleTable twiddleTable_close (half.val + j.val) 1 (by omega) hidx (by norm_num)
    have hcl := Math.Spectrum.tw64_lt twiddleTable twiddleTable_close (half.val + j.val) 0 (by omega) hidx (by norm_num)
    have hsl := Math.Spectrum.tw64_lt twiddleTable twiddleTable_close (half.val + j.val) 1 (by omega) hidx (by norm_num)
    have hcb' := (abs_le.1 hcb).1
    have hsb' := (abs_le.1 hsb).1
    step as ⟨i, hi⟩
    step as ⟨a1, ha1⟩
    step as ⟨c, hc'⟩
    step as ⟨s, hs'⟩
    have hcv : c.val = tw64 twiddleTable (half.val + j.val) 0 := by
      rw [← hi, hc', ha1]; exact tbl64_getElem _ 0 (by omega) (by norm_num) _ _
    have hsv : s.val = tw64 twiddleTable (half.val + j.val) 1 := by
      rw [← hi, hs', ha1]; exact tbl64_getElem _ 1 (by omega) (by norm_num) _ _
    step as ⟨a2, ha2⟩
    step as ⟨a0, ha0⟩
    step as ⟨a11, ha11⟩
    step as ⟨a3, ha3⟩
    step as ⟨b0, hb0⟩
    step as ⟨b1, hb1⟩
    have hsl' : scratch.val.length = 2 * 2 ^ e := hlen
    have ha2m : a2 ∈ scratch.val := by rw [ha2]; exact List.getElem_mem _
    have ha3m : a3 ∈ scratch.val := by rw [ha3]; exact List.getElem_mem _
    have ea0 : a0.val = ent a2 0 := by rw [ha0, getElem_eq_getD' _ _ 0#i128]; rfl
    have ea1 : a11.val = ent a2 1 := by rw [ha11, getElem_eq_getD' _ _ 0#i128]; rfl
    have eb0 : b0.val = ent a3 0 := by rw [hb0, getElem_eq_getD' _ _ 0#i128]; rfl
    have eb1 : b1.val = ent a3 1 := by rw [hb1, getElem_eq_getD' _ _ 0#i128]; rfl
    have hB0 := ent_bound a3 _ (hb a3 ha3m) (by norm_num) 0
    have hB1 := ent_bound a3 _ (hb a3 ha3m) (by norm_num) 1
    have hA0 := abs_lt.1 (ent_bound a2 _ (hb a2 ha2m) (by norm_num) 0)
    have hA1 := abs_lt.1 (ent_bound a2 _ (hb a2 ha2m) (by norm_num) 1)
    have hm1 := abs_le.1 (le_trans (mt_le (ent a3 0) c.val (by rw [hcv]; linarith) (by rw [hcv]; exact hcl)) (le_of_lt hB0))
    have hm2 := abs_le.1 (le_trans (mt_le (ent a3 1) s.val (by rw [hsv]; linarith) (by rw [hsv]; exact hsl)) (le_of_lt hB1))
    have hm3 := abs_le.1 (le_trans (mt_le (ent a3 0) s.val (by rw [hsv]; linarith) (by rw [hsv]; exact hsl)) (le_of_lt hB0))
    have hm4 := abs_le.1 (le_trans (mt_le (ent a3 1) c.val (by rw [hcv]; linarith) (by rw [hcv]; exact hcl)) (le_of_lt hB1))
    have hb0' := abs_lt.1 hB0
    have hb1' := abs_lt.1 hB1
    step with mul_twiddle_triple b0 c (by rw [eb0]; linarith) (by rw [eb0]; linarith) as ⟨i1, hi1⟩
    step with mul_twiddle_triple b1 s (by rw [eb1]; linarith) (by rw [eb1]; linarith) as ⟨i2, hi2⟩
    rw [eb0] at hi1
    rw [eb1] at hi2
    step as ⟨re, hre⟩
    step with mul_twiddle_triple b0 s (by rw [eb0]; linarith) (by rw [eb0]; linarith) as ⟨i3, hi3⟩
    step with mul_twiddle_triple b1 c (by rw [eb1]; linarith) (by rw [eb1]; linarith) as ⟨i4, hi4⟩
    rw [eb0] at hi3
    rw [eb1] at hi4
    step as ⟨im, him⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7⟩
    step as ⟨output1, ho1⟩
    step as ⟨i8, hi8⟩
    step as ⟨i9, hi9⟩
    step as ⟨i10, hi10⟩
    step as ⟨s1, hs1⟩
    step as ⟨j1, hj1⟩
    have hol' : output.val.length = L := hol
    have hlen1 : output1.val.length = L := by rw [ho1, Slice.set_val_eq, List.length_set]; exact hol'
    have hlen2 : s1.val.length = L := by rw [hs1, Slice.set_val_eq, List.length_set]; exact hlen1
    have hla2 : (laneOf scratch).getD j.val (0, 0) = (ent a2 0, ent a2 1) := by
      rw [laneOf_getD scratch j.val (by omega)]; simp only [← ha2]
    have hla3 : (laneOf scratch).getD (half.val + j.val) (0, 0) = (ent a3 0, ent a3 1) := by
      rw [← hi, laneOf_getD scratch i.val (by omega)]; simp only [← ha3]
    have hbf : bf scratch half.val j.val =
        ((a0.val + re.val, a11.val + im.val), (a0.val - re.val, a11.val - im.val)) := by
      unfold bf butterfly
      rw [hla2, hla3, hre, him, hi1, hi2, hi3, hi4, hcv, hsv, ea0, ea1]
    refine ⟨by omega, by rw [Slice.length]; exact hlen2, ?_, by omega⟩
    intro i' hi'
    rw [hs1, ho1, laneOf_set, laneOf_set, laneOf_set, laneOf_set]
    rw [hj1] at hi'
    have e7 : i7.val = 2 * j.val := hi7
    have e10 : i10.val = 2 * j.val + 1 := by rw [hi10, hi7]
    by_cases hij : i' = j.val
    · subst hij
      obtain ⟨m1, m2⟩ := ent_make i5 i6 (by simp)
      obtain ⟨m3, m4⟩ := ent_make i8 i9 (by simp)
      rw [hbf, e7, e10]
      simp only [Slice.set_val_eq, List.length_set, hol', show 2 * j.val + 1 < L by omega,
        show 2 * j.val < L by omega, and_self, if_true, show ¬ (2 * j.val = 2 * j.val + 1) by omega,
        if_false, m1, m2, m3, m4, hi5, hi6, hi8, hi9]
      try trivial
    · rw [e7, e10]
      simp only [Slice.set_val_eq, List.length_set, hol',
        show ¬ (2 * i' = 2 * j.val + 1 ∧ 2 * j.val + 1 < L) by omega,
        show ¬ (2 * i' = 2 * j.val ∧ 2 * j.val < L) by omega,
        show ¬ (2 * i' + 1 = 2 * j.val + 1 ∧ 2 * j.val + 1 < L) by omega,
        show ¬ (2 * i' + 1 = 2 * j.val ∧ 2 * j.val < L) by omega, if_false]
      exact hvals i' (by omega)
  · rename_i hj
    simp only [WP.spec_ok]
    have : j.val = half.val := by scalar_tac
    rw [this] at hvals
    exact ⟨hol, hvals⟩

theorem join_layer_triple (output scratch : Slice Slot) (e : ℕ)
    (he1 : 1 ≤ e) (he2 : e ≤ 8) (hlen : scratch.length = 2 * 2 ^ e)
    (hout : output.length = scratch.length)
    (hb : ∀ s ∈ scratch.val, ∀ x ∈ s.val, |x.val| < 2 ^ 124) :
    preparation.strict_spectrum.join_layer output scratch ⦃ out =>
      out.length = output.length ∧ laneOf out = joinLayer twiddleTable (laneOf scratch) ⦄ := by
  unfold preparation.strict_spectrum.join_layer
  step as ⟨half, hhalf⟩
  have hh : half.val = 2 ^ e := by rw [hhalf]; simp [hlen]
  have hloop : preparation.strict_spectrum.join_layer_loop output scratch half 0#usize ⦃ out =>
      out.length = output.length ∧ ∀ i < half.val,
        (laneOf out).getD (2 * i) (0, 0) = (bf scratch half.val i).1 ∧
        (laneOf out).getD (2 * i + 1) (0, 0) = (bf scratch half.val i).2 ⦄ := by
    unfold preparation.strict_spectrum.join_layer_loop
    apply loop.spec_decr_nat (fun x => half.val - x.2.val)
      (fun x => x.2.val ≤ half.val ∧ x.1.length = output.length ∧ ∀ i < x.2.val,
        (laneOf x.1).getD (2 * i) (0, 0) = (bf scratch half.val i).1 ∧
        (laneOf x.1).getD (2 * i + 1) (0, 0) = (bf scratch half.val i).2)
    · rintro ⟨o, j⟩ hinv
      dsimp only
      refine WP.spec_mono (join_body_triple scratch half e he1 he2 hh hlen output.length
        (by rw [hout, hlen]) hb o j hinv) ?_
      intro r hr; cases r <;> exact hr
    · refine ⟨by simp, rfl, ?_⟩
      intro i hi; simp at hi
  apply WP.spec_mono hloop
  · rintro out ⟨houtl, hv⟩
    refine ⟨houtl, ?_⟩
    have hJ := Math.Spectrum.joinLayer_length twiddleTable (laneOf scratch) (2 ^ e) (by rw [laneOf_length, hlen])
    apply List.ext_getElem
    · rw [laneOf_length, hJ, houtl, hout, hlen]
    · intro i h1 h2
      rw [getElem_eq_getD' _ _ (0, 0) h1, getElem_eq_getD' _ _ (0, 0) h2]
      obtain ⟨jj, hjj⟩ : ∃ jj, i = 2 * jj ∨ i = 2 * jj + 1 := ⟨i / 2, by omega⟩
      have hi2 : i < 2 * 2 ^ e := by rw [laneOf_length, houtl, hout, hlen] at h1; exact h1
      have hjh : jj < 2 ^ e := by omega
      obtain ⟨g1, g2⟩ := Math.Spectrum.joinLayer_get twiddleTable (laneOf scratch) (2 ^ e)
        (by rw [laneOf_length, hlen]) jj hjh
      obtain ⟨t1, t2⟩ := hv jj (by rw [hh]; exact hjh)
      rw [hh] at t1 t2
      rcases hjj with rfl | rfl
      · rw [g1, t1]; rfl
      · rw [g2, t2]; rfl

theorem cast32_val (x : Std.I32) : (IScalar.cast IScalarTy.I128 x).val = x.val := by
  rw [IScalar.cast_val_eq]
  simp only [IScalarTy.I128_numBits_eq, IScalarTy.I32_numBits_eq]
  have := x.hBounds
  simp only [IScalarTy.I32_numBits_eq] at this
  rw [Int.bmod_def]; norm_num at this ⊢; split_ifs <;> omega

theorem cast32_bound (x : Std.I32) : |(IScalar.cast IScalarTy.I128 x).val| ≤ 2 ^ 31 := by
  rw [cast32_val]
  have := x.hBounds
  simp only [IScalarTy.I32_numBits_eq] at this
  rw [abs_le]; norm_num at this ⊢; omega

theorem readI32_bound (s : Slice Std.I32) (i : ℕ) : |readI32 s i| ≤ 2 ^ 31 := by
  show |(s.val.getD i 0#i32).val| ≤ 2 ^ 31
  have := (s.val.getD i 0#i32).hBounds
  simp only [IScalarTy.I32_numBits_eq] at this
  rw [abs_le]; norm_num at this ⊢; omega

theorem readI32_getElem (s : Slice Std.I32) (k : ℕ) (h : k < s.val.length) : (s.val[k]'h).val = readI32 s k := by
  unfold readI32; rw [getElem_eq_getD' _ _ 0#i32 h]

theorem map4 (l : List Std.I128) (a b c d : ℤ) (h : l.map (fun x => x.val) = [a, b, c, d]) :
    ∃ x0 x1 x2 x3 : Std.I128, l = [x0, x1, x2, x3] ∧ x0.val = a ∧ x1.val = b ∧ x2.val = c ∧ x3.val = d := by
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, l⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨x0, x1, x2, x3, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem four_coefficients_triple (output : Slice Slot) (hout : output.length = 2)
    (cross : Slice Std.I32) (start stride : Std.Usize) (n : ℕ) (hc : cross.length = n)
    (hidx : start.val + 3 * stride.val < n) :
    preparation.strict_spectrum.four_coefficients output cross start stride ⦃ o =>
      o.length = 2 ∧ laneOf o = fourCoeffs twiddleTable (readI32 cross) start.val stride.val ⦄ := by
  have hcl : cross.val.length = n := hc
  unfold preparation.strict_spectrum.four_coefficients
  simp only [lift]
  step as ⟨x0, hx0⟩
  step as ⟨i2, hi2⟩
  step as ⟨x1, hx1⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨x2, hx2⟩
  step as ⟨i9, hi9⟩
  step as ⟨i10, hi10⟩
  step as ⟨x3, hx3⟩
  step with first_rotation_triple _ _ _ _ (cast32_bound _) (cast32_bound _) (cast32_bound _) (cast32_bound _)
    as ⟨af, haf⟩
  have e0 : (IScalar.cast IScalarTy.I128 x0).val = readI32 cross start.val := by
    rw [cast32_val, hx0, readI32_getElem]
  have e1 : (IScalar.cast IScalarTy.I128 x1).val = readI32 cross (start.val + stride.val) := by
    rw [cast32_val, hx1, readI32_getElem, hi2]
  have e2 : (IScalar.cast IScalarTy.I128 x2).val = readI32 cross (start.val + 2 * stride.val) := by
    rw [cast32_val, hx2, readI32_getElem, hi6, hi5]
  have e3 : (IScalar.cast IScalarTy.I128 x3).val = readI32 cross (start.val + 3 * stride.val) := by
    rw [cast32_val, hx3, readI32_getElem, hi10, hi9]
  rw [e0, e1, e2, e3] at haf
  obtain ⟨d0, d1, d2, d3, hw, h0, h1, h2, h3⟩ := map4 _ _ _ _ _ haf
  step*
  simp only [hw, List.getElem_cons_zero, List.getElem_cons_succ] at c0_post c1_post c2_post c3_post
  subst c0_post c1_post c2_post c3_post
  have ho : o.val = [Std.Array.make 2#usize [c0, c1] (by simp), Std.Array.make 2#usize [c2, c3] (by simp)] := by
    rw [o_post, output1_post, Slice.set_val_eq, Slice.set_val_eq]
    rcases hlo : output.val with _ | ⟨y0, _ | ⟨y1, rest⟩⟩
    · simp [Slice.length, hlo] at hout
    · simp [Slice.length, hlo] at hout
    · have : rest = [] := by
        have := hout; simp only [Slice.length, hlo, List.length_cons] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst this
      simp
  refine ⟨by simp [Slice.length, ho], ?_⟩
  simp only [laneOf, ho, fourCoeffs, List.map_cons, List.map_nil]
  obtain ⟨m0, m1⟩ := ent_make c0 c1 (by simp)
  obtain ⟨m2, m3⟩ := ent_make c2 c3 (by simp)
  rw [m0, m1, m2, m3, h0, h1, h2, h3]

theorem slots_bound (s : Slice Slot) (B : ℤ) (h : ∀ z ∈ laneOf s, |z.1| < B ∧ |z.2| < B) :
    ∀ a ∈ s.val, ∀ x ∈ a.val, |x.val| < B := by
  intro a ha x hx
  obtain ⟨col, hcol, rfl⟩ := List.getElem_of_mem hx
  have h2 : col < 2 := by simpa using hcol
  have hz : (ent a 0, ent a 1) ∈ laneOf s := by
    unfold laneOf; exact List.mem_map.2 ⟨a, ha, rfl⟩
  obtain ⟨b1, b2⟩ := h _ hz
  have e : (a.val[col]'hcol).val = ent a col := by
    unfold ent; rw [getElem_eq_getD' _ _ 0#i128 hcol]
  rw [e]
  interval_cases col
  · exact b1
  · exact b2

theorem laneOf_append (s1 s2 : Slice Slot) (s : Slice Slot) (h : s.val = s1.val ++ s2.val) :
    laneOf s = laneOf s1 ++ laneOf s2 := by
  unfold laneOf; rw [h, List.map_append]

theorem eight_coefficients_triple (output : Slice Slot) (hout : output.length = 4)
    (cross : Slice Std.I32) (start stride : Std.Usize) (n : ℕ) (hc : cross.length = n)
    (hidx : start.val + 7 * stride.val < n) :
    preparation.strict_spectrum.eight_coefficients output cross start stride ⦃ o =>
      o.length = 4 ∧ laneOf o = eightCoeffs twiddleTable (readI32 cross) start.val stride.val ⦄ := by
  unfold preparation.strict_spectrum.eight_coefficients
  step*
  have hs4 : s.length = 4 := by simp [Slice.length, s_post]
  step with four_coefficients_triple even even_post cross start i n hc (by omega) as ⟨e1, he1l, he1⟩
  step as ⟨i1, hi1⟩
  step with four_coefficients_triple odd (by rw [even_post1, hs4]) cross i1 i n hc (by omega)
    as ⟨o1, ho1l, ho1⟩
  obtain ⟨hsb, hsbl⟩ := even_post4 e1 o1 (by rw [he1l]) (by rw [ho1l, hs4])
  simp only [lift, bind_ok]
  have hL : (split_at_mut_back (e1, o1)).val.length = 4 := hsbl.trans hs4
  have hS2 : ((to_slice_mut_back (split_at_mut_back (e1, o1))).to_slice).val = e1.val ++ o1.val := by
    rw [to_slice_mut_back_post]
    simp only [Array.to_slice, Slice.from_val]
    rw [Array.from_slice_val _ _ (by rw [hL]; rfl)]
    exact hsb
  have hS2l : ((to_slice_mut_back (split_at_mut_back (e1, o1))).to_slice).length = 2 * 2 ^ 1 := by
    show (List.length _) = _
    rw [hS2, List.length_append]
    have a1 : e1.val.length = 2 := he1l
    have a2 : o1.val.length = 2 := by have := ho1l; simp only [Slice.length] at this hs4 ⊢; omega
    omega
  have hA : ∀ i, |readI32 cross i| ≤ ((2 ^ 31 : ℕ) : ℤ) := by
    intro i; push_cast; exact readI32_bound cross i
  have hb : ∀ a ∈ ((to_slice_mut_back (split_at_mut_back (e1, o1))).to_slice).val, ∀ x ∈ a.val,
      |x.val| < 2 ^ 124 := by
    apply slots_bound
    intro z hz
    rw [laneOf_append e1 o1 _ hS2, he1, ho1, List.mem_append] at hz
    have key : ∀ st, ∀ z ∈ fourCoeffs twiddleTable (readI32 cross) st i.val, |z.1| < 2 ^ 124 ∧ |z.2| < 2 ^ 124 := by
      intro st z hz
      have := Math.Spectrum.compLevel_bound twiddleTable twiddleTable_close (readI32 cross) (2 ^ 31) hA 1
        le_rfl (by norm_num) st i.val z hz
      push_cast at this
      constructor <;> linarith [this.1, this.2]
    rcases hz with hz | hz
    · exact key _ z hz
    · exact key _ z hz
  step with join_layer_triple output _ 1 le_rfl (by norm_num) hS2l (by rw [hout, hS2l]; norm_num) hb
    as ⟨out, houtl, hv⟩
  refine ⟨by rw [houtl, hout], ?_⟩
  rw [hv, laneOf_append e1 o1 _ hS2, he1, ho1, hi1, i_post]
  rfl

theorem fftDepth_le (n : ℕ) (hn : n = 512 ∨ n = 1024) : fftDepth n ≤ 6 := by
  rcases hn with rfl | rfl <;> decide

theorem fft_to_triple (cross : Slice Std.I32) (n : ℕ) (hn : n = 512 ∨ n = 1024)
    (hc : cross.length = n) (d : ℕ) :
    d ≤ fftDepth n → ∀ (output scratch : Slice Slot) (start stride : Std.Usize),
      stride.val * 2 ^ (d + 4) = n → start.val < stride.val → output.length = 2 ^ (d + 3) →
      scratch.length = 2 ^ (d + 3) →
      preparation.strict_spectrum.fft_to output scratch cross start stride ⦃ out scr =>
        out.length = 2 ^ (d + 3) ∧ scr.length = 2 ^ (d + 3) ∧
        laneOf out = fftTo twiddleTable (readI32 cross) d start.val stride.val ⦄ := by
  have hD := fftDepth_le n hn
  have hA : ∀ i, |readI32 cross i| ≤ ((2 ^ 31 : ℕ) : ℤ) := by
    intro i; push_cast; exact readI32_bound cross i
  induction d with
  | zero =>
    intro hd output scratch start stride hs hst hout hscr
    rw [preparation.strict_spectrum.fft_to]
    step*
    have hs16 : stride.val * 16 = n := by simpa using hs
    have hh : half.val = 4 := by rw [half_post]; simp [hout]
    rw [if_pos (UScalar.eq_of_val_eq (by rw [hh]; rfl))]
    step as ⟨i1, i1_post⟩
    step with eight_coefficients_triple even (by rw [even_post, hh]) cross start i1 n hc (by omega)
      as ⟨e1, he1l, he1⟩
    step as ⟨i2, hi2⟩
    step with eight_coefficients_triple odd (by rw [even_post1, hscr, hh]; norm_num) cross i2 i1 n hc
      (by omega) as ⟨o1, ho1l, ho1⟩
    obtain ⟨hsb, hsbl⟩ := even_post4 e1 o1 (by rw [he1l, hh]) (by rw [ho1l, hscr, hh]; norm_num)
    have hS2l : (split_at_mut_back (e1, o1)).length = 2 * 2 ^ 2 := by rw [hsbl, hscr]; norm_num
    have hb : ∀ a ∈ (split_at_mut_back (e1, o1)).val, ∀ x ∈ a.val, |x.val| < 2 ^ 124 := by
      apply slots_bound
      intro z hz
      rw [laneOf_append e1 o1 _ hsb, he1, ho1, List.mem_append] at hz
      have key : ∀ st, ∀ z ∈ eightCoeffs twiddleTable (readI32 cross) st i1.val,
          |z.1| < 2 ^ 124 ∧ |z.2| < 2 ^ 124 := by
        intro st z hz
        have := Math.Spectrum.compLevel_bound twiddleTable twiddleTable_close (readI32 cross) (2 ^ 31) hA 2
          (by norm_num) (by norm_num) st i1.val z hz
        push_cast at this
        constructor <;> linarith [this.1, this.2]
      rcases hz with hz | hz
      · exact key _ z hz
      · exact key _ z hz
    step with join_layer_triple output _ 2 (by norm_num) (by norm_num) hS2l (by rw [hout, hS2l]; norm_num) hb
      as ⟨out, houtl, hv⟩
    refine ⟨by rw [houtl, hout], by rw [hsbl, hscr], ?_⟩
    rw [hv, laneOf_append e1 o1 _ hsb, he1, ho1, hi2, i1_post]
    rfl
  | succ d ih =>
    intro hd output scratch start stride hs hst hout hscr
    rw [preparation.strict_spectrum.fft_to]
    have hp : 2 ^ (d + 1 + 3) = 2 * 2 ^ (d + 3) := by ring
    have hp8 : 8 ≤ 2 ^ (d + 3) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (d + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hs' : stride.val * 2 * 2 ^ (d + 4) = n := by rw [← hs]; ring
    have hn1 : n ≤ 1024 := by rcases hn with rfl | rfl <;> norm_num
    have hstr : 2 * stride.val ≤ n := by
      rw [← hs]
      have h2 : 2 ≤ 2 ^ (d + 1 + 4) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (d + 1 + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc 2 * stride.val = stride.val * 2 := by ring
        _ ≤ stride.val * 2 ^ (d + 1 + 4) := Nat.mul_le_mul_left _ h2
    step as ⟨half, half_post⟩
    have hh : half.val = 2 ^ (d + 3) := by rw [half_post]; simp [hout, hp]
    step
    split
    · rename_i h4
      exfalso
      have : half.val = 4 := by rw [h4]; rfl
      omega
    · simp only [bind_tc_eq, Std.bind_assoc]
      obtain ⟨⟨⟨first, second⟩, back1⟩, hs1, first_post, first_post1, -, -, first_post4⟩ := exists_ok_of_spec
        (core.slice.Slice.split_at_mut.spec output half (by rw [hh, hout, hp]; omega))
      simp only [hs1, bind_ok, bind_tc_ok, uncurry_apply_pair]
      simp only at first_post first_post1 first_post4
      step as ⟨i1, i1_post⟩
      obtain ⟨⟨e1, f1⟩, hr1, he1l, hf1l, he1⟩ := exists_ok_of_spec
        (ih (by omega) even first start i1 (by rw [i1_post]; rw [← hs']; ring) (by omega)
          (by rw [even_post, hh]) (by rw [first_post, hh]))
      simp only [hr1, bind_ok, bind_tc_ok]
      step as ⟨i2, hi2⟩
      obtain ⟨⟨o1, s1⟩, hr2, ho1l, hs1l, ho1⟩ := exists_ok_of_spec
        (ih (by omega) odd second i2 i1 (by rw [i1_post]; rw [← hs']; ring) (by omega)
          (by rw [even_post1, hh, hscr, hp]; omega) (by rw [first_post1, hh, hout, hp]; omega))
      simp only [hr2, bind_ok, bind_tc_ok]
      obtain ⟨hsb, hsbl⟩ := even_post4 e1 o1 (by rw [he1l, hh]) (by rw [ho1l, hh, hscr, hp]; omega)
      obtain ⟨hob, hobl⟩ := first_post4 f1 s1 (by rw [hf1l, hh]) (by rw [hs1l, hh, hout, hp]; omega)
      have hS2l : (split_at_mut_back (e1, o1)).length = 2 * 2 ^ (d + 3) := by rw [hsbl, hscr, hp]
      have hb : ∀ a ∈ (split_at_mut_back (e1, o1)).val, ∀ x ∈ a.val, |x.val| < 2 ^ 124 := by
        apply slots_bound
        intro z hz
        rw [laneOf_append e1 o1 _ hsb, he1, ho1, List.mem_append] at hz
        have h3 : (3 : ℤ) ^ (d + 2) ≤ 3 ^ 8 := pow_le_pow_right₀ (by norm_num) (by omega)
        have key : ∀ st, ∀ z ∈ fftTo twiddleTable (readI32 cross) d st i1.val,
            |z.1| < 2 ^ 124 ∧ |z.2| < 2 ^ 124 := by
          intro st z hz
          have := Math.Spectrum.fftTo_abs_le twiddleTable twiddleTable_close d (by omega) (readI32 cross)
            (2 ^ 31) hA st i1.val z hz
          push_cast at this
          have hc' : (3 : ℤ) ^ (d + 2) * (2 ^ 66 * 2 ^ 31 + 1) ≤ 3 ^ 8 * (2 ^ 66 * 2 ^ 31 + 1) :=
            mul_le_mul_of_nonneg_right h3 (by norm_num)
          constructor <;> linarith [this.1, this.2]
        rcases hz with hz | hz
        · exact key _ z hz
        · exact key _ z hz
      step with join_layer_triple _ _ (d + 3) (by omega) (by omega) hS2l (by rw [hobl, hS2l, hout, hp]) hb
        as ⟨out, houtl, hv⟩
      refine ⟨by rw [houtl, hobl, hout], by rw [hsbl, hscr], ?_⟩
      rw [hv, laneOf_append e1 o1 _ hsb, he1, ho1, hi2, i1_post]
      rfl

/-! ### `bad_gram` and `select_mask` -/

/-- The top bit of `x | (−x mod 2^64)` is `1` iff `x ≠ 0`. -/
theorem nz_top (x : ℕ) (hx : x < 2 ^ 64) :
    (x ||| (2 ^ 64 - x) % 2 ^ 64) / 2 ^ 63 = if x = 0 then 0 else 1 := by
  by_cases h0 : x = 0
  · subst h0; rfl
  · rw [if_neg h0]
    have hm : (2 ^ 64 - x) % 2 ^ 64 = 2 ^ 64 - x := Nat.mod_eq_of_lt (by omega)
    rw [hm]
    have hlt : x ||| (2 ^ 64 - x) < 2 ^ 64 := Nat.or_lt_two_pow hx (by omega)
    have hge : 2 ^ 63 ≤ x ||| (2 ^ 64 - x) := by
      by_cases hb : 2 ^ 63 ≤ x
      · exact le_trans hb Nat.left_le_or
      · exact le_trans (by omega) Nat.right_le_or
    omega

theorem u64_wneg_val (x : Std.U64) :
    (⟨-x.bv⟩ : Std.U64).val = (2 ^ 64 - x.val) % 2 ^ 64 := by
  show (-x.bv).toNat = _
  rw [BitVec.toNat_neg]; rfl

theorem bit_and (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) : (a &&& b) = a * b := by
  interval_cases a <;> interval_cases b <;> rfl

theorem one_xor (t : ℕ) (ht : t ≤ 1) : (1 ^^^ t) = 1 - t := by
  interval_cases t <;> rfl

/-- The admission test of a Gram word, on the unsigned 128-bit word `W` (`W` = the word mod `2^128`). -/
theorem badgram_arith (W : ℕ) (hW : W < 2 ^ 128) :
    let off := (W / 2 ^ 64 % 2 ^ 64 + (2 ^ 64 - 16)) % 2 ^ 64
    let nz := off ||| W % 2 ^ 64
    let nonzero := (nz ||| (2 ^ 64 - nz) % 2 ^ 64) / 2 ^ 63
    let below := (off + (2 ^ 128 - (2 ^ 24 - 16))) % 2 ^ 128 / 2 ^ 64 % 2 ^ 64 % 2
    1 - nonzero * below = if 16 * 2 ^ 64 < W ∧ W < 2 ^ 88 then 0 else 1 := by
  intro off nz nonzero below
  have hoff : off < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
  have hlo : W % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
  have hnz : nz < 2 ^ 64 := Nat.or_lt_two_pow hoff hlo
  have hnz0 : nz = 0 ↔ off = 0 ∧ W % 2 ^ 64 = 0 := Nat.or_eq_zero_iff
  have hnon : nonzero = if nz = 0 then 0 else 1 := nz_top nz hnz
  have hbel : below = if off < 2 ^ 24 - 16 then 1 else 0 := by
    show (off + (2 ^ 128 - (2 ^ 24 - 16))) % 2 ^ 128 / 2 ^ 64 % 2 ^ 64 % 2 = _
    split_ifs <;> omega
  have hoffv : off = (W / 2 ^ 64 % 2 ^ 64 + (2 ^ 64 - 16)) % 2 ^ 64 := rfl
  rw [hnon, hbel]
  by_cases hz : nz = 0
  · rw [if_pos hz]
    obtain ⟨h1, h2⟩ := hnz0.1 hz
    simp only [zero_mul, Nat.sub_zero]
    rw [if_neg (show ¬ (16 * 2 ^ 64 < W ∧ W < 2 ^ 88) by omega)]
  · rw [if_neg hz]
    have hz' : ¬ (off = 0 ∧ W % 2 ^ 64 = 0) := fun h => hz (hnz0.2 h)
    split_ifs <;> omega

theorem bad_gram_triple (gram : Std.I128) :
    preparation.strict_spectrum.bad_gram gram ⦃ r =>
      r.val = if (gram.val ≤ (diagonalMin : ℤ) ∨ gram.val ≥ (diagonalMax : ℤ)) then 1 else 0 ⦄ := by
  unfold preparation.strict_spectrum.bad_gram
  simp only [lift, core.num.U64.wrapping_neg, bind_ok, bind_tc_ok]
  step*
  have hWlt : (IScalar.hcast UScalarTy.U128 gram).val < 2 ^ 128 := by
    have := (IScalar.hcast UScalarTy.U128 gram).hBounds; simpa using this
  have hc64 : ∀ x : Std.U128, (UScalar.cast UScalarTy.U64 x).val = x.val % 2 ^ 64 := by
    intro x; rw [UScalar.cast_val_eq]; simp
  set W := (IScalar.hcast UScalarTy.U128 gram).val with hW
  have hoff : (core.num.U64.wrapping_sub (UScalar.cast UScalarTy.U64 i) 16#u64).val =
      (W / 2 ^ 64 % 2 ^ 64 + (2 ^ 64 - 16)) % 2 ^ 64 := by
    rw [core.num.U64.wrapping_sub_val_eq, hc64, i_post, Nat.shiftRight_eq_div_pow]
    simp [U64.size_def, U64.numBits]
  have hlo : (UScalar.cast UScalarTy.U64 (IScalar.hcast UScalarTy.U128 gram)).val = W % 2 ^ 64 := hc64 _
  set off := (W / 2 ^ 64 % 2 ^ 64 + (2 ^ 64 - 16)) % 2 ^ 64 with hoffd
  have hnzv : (core.num.U64.wrapping_sub (UScalar.cast UScalarTy.U64 i) 16#u64 |||
      UScalar.cast UScalarTy.U64 (IScalar.hcast UScalarTy.U128 gram)).val = off ||| W % 2 ^ 64 := by
    rw [UScalar.val_or, hoff, hlo]
  have hnon : nonzero.val = ((off ||| W % 2 ^ 64) ||| (2 ^ 64 - (off ||| W % 2 ^ 64)) % 2 ^ 64) / 2 ^ 63 := by
    rw [nonzero_post, UScalar.val_or, u64_wneg_val, hnzv, Nat.shiftRight_eq_div_pow]
  have hi7 : i7.val = 2 ^ 24 - 16 := by
    rw [i7_post, i6_post]; simp [Nat.shiftLeft_eq, U128.size_def, U128.numBits]
  have hi8 : i8.val = (off + (2 ^ 128 - (2 ^ 24 - 16))) % 2 ^ 128 / 2 ^ 64 := by
    rw [i8_post, core.num.U128.wrapping_sub_val_eq, core.convert.num.FromU128U64.from_val_eq, hoff, hi7,
      Nat.shiftRight_eq_div_pow]
    simp [U128.size_def, U128.numBits]
  have hbel : (UScalar.cast UScalarTy.U64 i8 &&& 1#u64).val =
      (off + (2 ^ 128 - (2 ^ 24 - 16))) % 2 ^ 128 / 2 ^ 64 % 2 ^ 64 % 2 := by
    rw [UScalar.val_and, hc64, hi8, show (1#u64 : Std.U64).val = 1 from rfl, Nat.and_one_is_mod]
  have hN : (((off ||| W % 2 ^ 64) ||| (2 ^ 64 - (off ||| W % 2 ^ 64)) % 2 ^ 64) / 2 ^ 63) ≤ 1 := by
    rw [nz_top _ (Nat.or_lt_two_pow (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)))]
    split_ifs <;> norm_num
  have hB : (off + (2 ^ 128 - (2 ^ 24 - 16))) % 2 ^ 128 / 2 ^ 64 % 2 ^ 64 % 2 ≤ 1 := by omega
  rw [UScalar.val_xor, UScalar.val_and, hnon, hbel, show (1#u64 : Std.U64).val = 1 from rfl,
    bit_and _ _ hN hB, one_xor _ (by nlinarith)]
  have key := badgram_arith W hWlt
  simp only at key
  rw [key, hW, i128_hcast128_val]
  have hg := gram.hBounds
  simp only [IScalarTy.I128_numBits_eq] at hg
  unfold asUnsigned diagonalMin diagonalMax
  split_ifs <;> omega

/-! ### The constants of the self-adjoint transform -/

/-- The signed `rx` value of entry `i` of the flat tables `RNJ_LO`, `RNJ_MID`, `RNJ_HI` (the limbs
that `rnj(i)` assembles). -/
def rnjVal (i : ℕ) : ℤ :=
  asSigned 96 ((preparation.strict_spectrum.RNJ_LO.val.getD i 0#u32).val +
    (preparation.strict_spectrum.RNJ_MID.val.getD i 0#u32).val * 2 ^ 32 +
    (preparation.strict_spectrum.RNJ_HI.val.getD i 0#u32).val * 2 ^ 64)

/-- The constants of `strict_spectrum.rs` (`rnj`, `RNJ_TAIL`, `SQRT2`, `SQRT2_TAIL`) as
`Spec.SelfAdjoint.Consts`: the extracted words at the indices the merges read (`2 ≤ i < 512`),
`refConsts` elsewhere (never read). -/
def selfadjConsts : FalconQ64.Spec.SelfAdjoint.Consts where
  rnj := fun i => if 2 ≤ i ∧ i < 512 then rnjVal i else Math.SelfAdjoint.refConsts.rnj i
  tail := fun i => if 2 ≤ i ∧ i < 512 then
      (preparation.strict_spectrum.RNJ_TAIL.val.getD i 0#i32).val
    else Math.SelfAdjoint.refConsts.tail i
  sqrt2 := SelfAdjoint.rxV preparation.strict_spectrum.SQRT2
  sqrt2Tail := preparation.strict_spectrum.SQRT2_TAIL.val

/-- Entries `start … start + count − 1` of the extracted tables agree with `refConsts`. -/
def tablesOk (start count : ℕ) : Bool :=
  (List.range count).all fun k =>
    decide (rnjVal (start + k) = Math.SelfAdjoint.refConsts.rnj (start + k)) &&
      decide ((preparation.strict_spectrum.RNJ_TAIL.val.getD (start + k) 0#i32).val =
        Math.SelfAdjoint.refConsts.tail (start + k))

theorem tables_ok_0 : tablesOk 2 126 = true := by decide +kernel
theorem tables_ok_1 : tablesOk 128 128 = true := by decide +kernel
theorem tables_ok_2 : tablesOk 256 128 = true := by decide +kernel
theorem tables_ok_3 : tablesOk 384 128 = true := by decide +kernel
theorem sqrt2_ok : SelfAdjoint.rxV preparation.strict_spectrum.SQRT2 = Math.SelfAdjoint.refConsts.sqrt2 ∧
    preparation.strict_spectrum.SQRT2_TAIL.val = Math.SelfAdjoint.refConsts.sqrt2Tail := by
  constructor <;> decide +kernel

theorem tablesOk_get (start count k : ℕ) (h : tablesOk start count = true) (hk : k < count) :
    rnjVal (start + k) = Math.SelfAdjoint.refConsts.rnj (start + k) ∧
      (preparation.strict_spectrum.RNJ_TAIL.val.getD (start + k) 0#i32).val =
        Math.SelfAdjoint.refConsts.tail (start + k) := by
  unfold tablesOk at h
  rw [List.all_eq_true] at h
  have := h k (List.mem_range.2 hk)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

theorem tables_agree (i : ℕ) (h1 : 2 ≤ i) (h2 : i < 512) :
    rnjVal i = Math.SelfAdjoint.refConsts.rnj i ∧
      (preparation.strict_spectrum.RNJ_TAIL.val.getD i 0#i32).val = Math.SelfAdjoint.refConsts.tail i := by
  by_cases a : i < 128
  · have := tablesOk_get 2 126 (i - 2) tables_ok_0 (by omega); rwa [show 2 + (i - 2) = i by omega] at this
  by_cases b : i < 256
  · have := tablesOk_get 128 128 (i - 128) tables_ok_1 (by omega); rwa [show 128 + (i - 128) = i by omega] at this
  by_cases c : i < 384
  · have := tablesOk_get 256 128 (i - 256) tables_ok_2 (by omega); rwa [show 256 + (i - 256) = i by omega] at this
  · have := tablesOk_get 384 128 (i - 384) tables_ok_3 (by omega); rwa [show 384 + (i - 384) = i by omega] at this

theorem consts_ext (A B : FalconQ64.Spec.SelfAdjoint.Consts) (h1 : A.rnj = B.rnj) (h2 : A.tail = B.tail)
    (h3 : A.sqrt2 = B.sqrt2) (h4 : A.sqrt2Tail = B.sqrt2Tail) : A = B := by
  cases A; cases B; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl

/-- The extracted tables are the reference constants (`Math.SelfAdjoint.refConsts`, checked
against the sine witness of `Cert/Twiddle`): a kernel check of the 510 entries read and of `√2`. -/
theorem selfadjConsts_eq : selfadjConsts = Math.SelfAdjoint.refConsts := by
  apply consts_ext
  · funext i
    simp only [selfadjConsts]
    split_ifs with h
    · exact (tables_agree i h.1 h.2).1
    · rfl
  · funext i
    simp only [selfadjConsts]
    split_ifs with h
    · exact (tables_agree i h.1 h.2).2
    · rfl
  · simp only [selfadjConsts]; exact sqrt2_ok.1
  · simp only [selfadjConsts]; exact sqrt2_ok.2

theorem flat_index (a : Std.Array Std.U32 512#usize) (i : Std.Usize) (h : i.val < 512) :
    Std.Array.index_usize a i = ok (a.val.getD i.val 0#u32) := by
  have hl : i.val < a.val.length := by
    have h512 : a.val.length = 512 := by have := a.property; simpa using this
    omega
  simp [Std.Array.index_usize, List.getElem?_eq_getElem hl, List.getD_eq_getElem?_getD]

/-- `rnj(i)` assembles the three limbs: `TableReads` for the merges. -/
theorem selfadj_reads : SelfAdjoint.TableReads selfadjConsts 2 512 := by
  intro i h1 h2
  constructor
  · unfold preparation.strict_spectrum.rnj
    rw [flat_index _ _ h2, flat_index _ _ h2, flat_index _ _ h2]
    simp only [bind_ok, WP.spec_ok]
    simp only [selfadjConsts, if_pos (show 2 ≤ i.val ∧ i.val < 512 from ⟨h1, h2⟩)]
    unfold SelfAdjoint.rxV SelfAdjoint.rxU rnjVal
    simp only [SelfAdjoint.limb_make0, SelfAdjoint.limb_make1, SelfAdjoint.limb_make2]
  · have hl : i.val < preparation.strict_spectrum.RNJ_TAIL.val.length := by
      have h512 : preparation.strict_spectrum.RNJ_TAIL.val.length = 512 := by
        have := preparation.strict_spectrum.RNJ_TAIL.property; simpa using this
      omega
    have : Std.Array.index_usize preparation.strict_spectrum.RNJ_TAIL i =
        ok (preparation.strict_spectrum.RNJ_TAIL.val[i.val]'hl) := by
      simp [Std.Array.index_usize, List.getElem?_eq_getElem hl]
    rw [this, WP.spec_ok]
    simp only [selfadjConsts]
    rw [if_pos ⟨h1, h2⟩, getElem_eq_getD' _ _ 0#i32 hl]

/-! ### Constants and helpers of `evaluate` -/

theorem select_mask_val (take : Bool) :
    falcon_scalar.select_mask take ⦃ r => r.val = if take then 2 ^ 64 - 1 else 0 ⦄ := by
  unfold falcon_scalar.select_mask
  cases take <;> simp [core.hint.select_unpredictable, WP.spec_ok] <;> rfl

theorem u128_not_val (x : Std.U128) : (~~~x).val = 2 ^ 128 - 1 - x.val := by
  simp only [UScalar.val, UScalar.bv_not, BitVec.toNat_not, UScalarTy.U128_numBits_eq]

theorem SAFE_DIAGONAL_triple : preparation.SAFE_DIAGONAL ⦃ r => r.val = safeDiagonal ⦄ := by
  unfold preparation.SAFE_DIAGONAL
  simp only [lift]
  step*
  simp only [r_post, safeDiagonal, U128.size, U128.numBits, UScalar.cast_val_eq]
  have : Q.val = 12289 := by unfold Q; rfl
  rw [this]
  norm_num [Nat.shiftLeft_eq]

theorem ROOT_LIMIT_triple : ROOT_LIMIT ⦃ r => r.val = Storage.rootLimit ⦄ := by
  unfold ROOT_LIMIT
  simp only [ROOT_CELL_BYTES]
  step*
  simp only [r_post, i1_post, i_post]
  simp only [Storage.rootLimit, Storage.rootCellBytes, I128.size, I128.numBits]
  norm_num [Int.bmod, Int.shiftLeft_eq]

theorem sget_set (o : Slice Std.I128) (r : Std.Usize) (x : Std.I128) (hr : r.val < o.length) (i : ℕ) :
    (o.set r x).val.getD i 0#i128 = if i = r.val then x else o.val.getD i 0#i128 := by
  rw [Slice.set_val_eq]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : r.val = i
  · subst h; simp [hr]
  · simp [h, Ne.symm h]

theorem fromU32Bool_val (b : Bool) : (core.convert.num.FromU32Bool.from b).val = b.toNat := by
  cases b <;> rfl

theorem mask_combine (b : Bool) :
    (if b = true then 2 ^ 64 - 1 else 0) <<< 64 % U128.size ||| (if b = true then 2 ^ 64 - 1 else 0) = mask128 b := by
  cases b <;> simp only [U128.size_def, U128.numBits, mask128] <;> decide +kernel

/-- The Spec slot of slot `j`: Gram word from the `rx` word `R[j]`, cross lane from `S`. -/
def slotOut (S : Slice Slot) (R : List (Std.Array Std.U32 3#usize)) (j : ℕ) : SlotOut :=
  evaluateSlotD (SelfAdjoint.rxV (R.getD j (Std.Array.repeat 3#usize 0#u32))) ((laneOf S).getD j (0, 0))

def evInv (S : Slice Slot) (R : List (Std.Array Std.U32 3#usize)) (slots : ℕ) (diag roots : Slice Std.I128)
    (bad : Std.U32) (j : ℕ) : Prop :=
  j ≤ slots ∧ diag.length = slots ∧ roots.length = 2 * slots ∧
  (∀ i < j, (diag.val.getD i 0#i128).val = (slotOut S R i).gram ∧
    (roots.val.getD i 0#i128).val = (slotOut S R i).re ∧
    (roots.val.getD (slots + i) 0#i128).val = (slotOut S R i).im) ∧
  (bad.val ≠ 0 ↔ ∃ i < j, (slotOut S R i).bad = true)

theorem rxV_bounds (w : Std.Array Std.U32 3#usize) : -2 ^ 95 ≤ SelfAdjoint.rxV w ∧ SelfAdjoint.rxV w < 2 ^ 95 := by
  unfold SelfAdjoint.rxV asSigned
  have := SelfAdjoint.rxU_lt w
  split_ifs <;> omega

set_option maxHeartbeats 8000000 in
theorem evaluate_body_triple (S : Slice Slot) (real : Slice (Std.Array Std.U32 3#usize))
    (slots : Std.Usize) (hSl : S.length = slots.val) (hRl : real.length = slots.val)
    (diag roots : Slice Std.I128) (bad : Std.U32) (j : Std.Usize)
    (hinv : evInv S real.val slots.val diag roots bad j.val) :
    preparation.strict_spectrum.evaluate_loop.body real slots S diag roots bad j ⦃ r =>
      match r with
      | .done y => evInv S real.val slots.val y.1 y.2.1 y.2.2 slots.val
      | .cont x => evInv S real.val slots.val x.1 x.2.1 x.2.2.1 x.2.2.2.val ∧
          slots.val - x.2.2.2.val < slots.val - j.val ⦄ := by
  obtain ⟨hj, hdl, hrl, hvals, hbad⟩ := hinv
  unfold preparation.strict_spectrum.evaluate_loop.body
  split
  · rename_i hjs
    have hjv : j.val < slots.val := by scalar_tac
    step as ⟨a, ha⟩
    step as ⟨cr, hcr⟩
    step as ⟨ci, hci⟩
    step as ⟨a1, ha1⟩
    step with SelfAdjoint.rx_word_triple a1 as ⟨gram, hgram⟩
    have hjS : j.val < S.val.length := by have : S.val.length = slots.val := hSl; omega
    have hjR : j.val < real.val.length := by have : real.val.length = slots.val := hRl; omega
    have hlane : (laneOf S).getD j.val (0, 0) = (cr.val, ci.val) := by
      rw [laneOf_getD S j.val hjS]
      rw [hcr, hci, ha, getElem_eq_getD' _ _ 0#i128, getElem_eq_getD' _ _ 0#i128]; rfl
    have hG : gram.val = SelfAdjoint.rxV (real.val.getD j.val (Std.Array.repeat 3#usize 0#u32)) := by
      rw [hgram, ha1, ← getElem_eq_getD' _ _ _ hjR]; rfl
    have hGb := rxV_bounds (real.val.getD j.val (Std.Array.repeat 3#usize 0#u32))
    rw [← hG] at hGb
    step with bad_gram_triple gram as ⟨i, hi⟩
    set INV := (decide (gram.val ≤ (diagonalMin : ℤ)) || decide (gram.val ≥ (diagonalMax : ℤ))) with hINV
    have hbI : (i != 0#u64) = INV := by
      have hiv : i.val = if INV = true then 1 else 0 := by
        rw [hi, hINV]; simp only [Bool.or_eq_true, decide_eq_true_eq]
      cases hc : INV
      · rw [hc] at hiv; simp only [Bool.false_eq_true, if_false] at hiv
        have : i = 0#u64 := UScalar.eq_of_val_eq (by rw [hiv]; rfl)
        rw [this]; rfl
      · rw [hc] at hiv; simp only [if_true] at hiv
        have : i ≠ 0#u64 := fun h => by rw [h] at hiv; simp at hiv
        simpa using this
    rw [hbI]
    step with select_mask_val INV as ⟨word, hword⟩
    simp only [lift]
    step as ⟨i11, hi11, _⟩
    step with SAFE_DIAGONAL_triple as ⟨i16, hi16⟩
    have hmask : (i11 ||| core.convert.num.FromU128U64.from word).val = mask128 INV := by
      rw [UScalar.val_or, hi11, core.convert.num.FromU128U64.from_val_eq, hword]
      exact mask_combine INV
    have hadmE : ((IScalar.hcast UScalarTy.U128 gram &&& ~~~(i11 ||| core.convert.num.FromU128U64.from word)) |||
        (i16 &&& (i11 ||| core.convert.num.FromU128U64.from word))).val =
        (asUnsigned 128 gram.val &&& (2 ^ 128 - 1 - mask128 INV)) ||| (safeDiagonal &&& mask128 INV) := by
      rw [UScalar.val_or, UScalar.val_and, UScalar.val_and, u128_not_val, hmask, i128_hcast128_val, hi16]
    have hadm2 := Math.Spectrum.admitted_eq gram.val (by linarith) (by linarith)
    simp only [] at hadm2
    have hDv : ((IScalar.hcast UScalarTy.U128 gram &&& ~~~(i11 ||| core.convert.num.FromU128U64.from word)) |||
        (i16 &&& (i11 ||| core.convert.num.FromU128U64.from word))).val =
        if INV = true then safeDiagonal else gram.val.toNat := by rw [hadmE]; exact hadm2
    have hDr : 16 * 2 ^ 64 < (if INV = true then safeDiagonal else gram.val.toNat) ∧
        (if INV = true then safeDiagonal else gram.val.toNat) < 2 ^ 88 := by
      by_cases h : INV = true
      · rw [if_pos h]; unfold safeDiagonal; norm_num
      · rw [if_neg h]
        rw [hINV] at h
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at h
        unfold diagonalMin diagonalMax at h
        have h0 : 0 ≤ gram.val := by push_cast at h; linarith [h.1]
        have e : ((gram.val.toNat : ℕ) : ℤ) = gram.val := Int.toNat_of_nonneg h0
        constructor
        · have : ((16 * 2 ^ 64 : ℕ) : ℤ) < (gram.val.toNat : ℤ) := by rw [e]; push_cast at h ⊢; linarith [h.1]
          exact_mod_cast this
        · have : (gram.val.toNat : ℤ) < ((2 ^ 88 : ℕ) : ℤ) := by rw [e]; push_cast at h ⊢; linarith [h.2]
          exact_mod_cast this
    step as ⟨s, hs⟩
    step with NewtonRoot.root_reciprocal_triple _ (by rw [hDv]; exact hDr.1) (by rw [hDv]; exact hDr.2)
      as ⟨rc, rc1, rc2, rc3, rc4, rc5⟩
    rw [hDv] at rc1 rc2
    have hrc : (⟨(rc.high.val : ℤ) * 2 ^ 64 + rc.low.val, rc.shift.val⟩ : NewtonRoot) =
        newtonPrepare (if INV = true then safeDiagonal else gram.val.toNat) := by
      rw [rc1, rc2]
    step with NewtonRoot.round_root_triple cr rc rc4 rc5 rc3 as ⟨re, hre⟩
    step with NewtonRoot.round_root_triple ci rc rc4 rc5 rc3 as ⟨im, him⟩
    rw [hrc] at hre him
    step as ⟨roots1, hr1⟩
    step as ⟨i18, hi18⟩
    step as ⟨s1, hs1⟩
    step with ROOT_LIMIT_triple as ⟨i19, hi19⟩
    have hRL : i19.val = 2 ^ 79 := by rw [hi19]; unfold Storage.rootLimit Storage.rootCellBytes; norm_num
    step as ⟨i20, hi20⟩
    step as ⟨i21, hi21⟩
    step as ⟨j1, hj1⟩
    -- the Spec slot
    have hSO : slotOut S real.val j.val = evaluateSlotD gram.val (cr.val, ci.val) := by
      unfold slotOut; rw [hlane, ← hG]
    have hadm3 := Math.Spectrum.admitted_eq gram.val (by linarith) (by linarith)
    simp only [] at hadm3
    have hre' : re.val = (slotOut S real.val j.val).re := by
      rw [hSO, hre]
      show _ = newtonRoundRoot cr.val (newtonPrepare ((asUnsigned 128 gram.val &&& (2 ^ 128 - 1 - mask128 INV)) |||
        (safeDiagonal &&& mask128 INV)))
      rw [hadm3]
    have him' : im.val = (slotOut S real.val j.val).im := by
      rw [hSO, him]
      show _ = newtonRoundRoot ci.val (newtonPrepare ((asUnsigned 128 gram.val &&& (2 ^ 128 - 1 - mask128 INV)) |||
        (safeDiagonal &&& mask128 INV)))
      rw [hadm3]
    have hgram' : gram.val = (slotOut S real.val j.val).gram := by rw [hSO]; rfl
    have hcond : (INV || decide (re < i20) || decide (re ≥ i19) || decide (im < i21) || decide (im ≥ i19)) =
        (slotOut S real.val j.val).bad := by
      rw [hSO]
      show _ = (INV || decide ((evaluateSlotD gram.val (cr.val, ci.val)).re < -Storage.rootLimit) ||
        decide ((evaluateSlotD gram.val (cr.val, ci.val)).re ≥ Storage.rootLimit) ||
        decide ((evaluateSlotD gram.val (cr.val, ci.val)).im < -Storage.rootLimit) ||
        decide ((evaluateSlotD gram.val (cr.val, ci.val)).im ≥ Storage.rootLimit))
      rw [← hSO, ← hre', ← him']
      have r1 : decide (re < i20) = decide (re.val < -Storage.rootLimit) :=
        decide_eq_decide.mpr (by rw [IScalar.lt_equiv, hi20, hi19])
      have r2 : decide (re ≥ i19) = decide (re.val ≥ Storage.rootLimit) :=
        decide_eq_decide.mpr (by rw [ge_iff_le, ge_iff_le, IScalar.le_equiv, hi19])
      have r3 : decide (im < i21) = decide (im.val < -Storage.rootLimit) :=
        decide_eq_decide.mpr (by rw [IScalar.lt_equiv, hi21, hi19])
      have r4 : decide (im ≥ i19) = decide (im.val ≥ Storage.rootLimit) :=
        decide_eq_decide.mpr (by rw [ge_iff_le, ge_iff_le, IScalar.le_equiv, hi19])
      rw [r1, r2, r3, r4]
    rw [hcond]
    have hjl : j.val < diag.length := by rw [hdl]; exact hjv
    have hjr : j.val < roots.length := by rw [hrl]; omega
    have hi18v : i18.val = slots.val + j.val := hi18
    have hi18l : i18.val < roots1.length := by
      rw [hr1, hi18v]; simp only [Slice.length, Slice.set_val_eq, List.length_set] at hrl ⊢; omega
    refine ⟨⟨by omega, ?_, ?_, ?_, ?_⟩, by omega⟩
    · rw [hs]; simp only [Slice.length, Slice.set_val_eq, List.length_set] at hdl ⊢; exact hdl
    · rw [hs1, hr1]; simp only [Slice.length, Slice.set_val_eq, List.length_set] at hrl ⊢; exact hrl
    · intro i' hi'
      rw [hs, hs1, sget_set _ _ _ hjl, sget_set _ _ _ hi18l, sget_set _ _ _ hi18l, hr1,
        sget_set _ _ _ hjr, sget_set _ _ _ hjr, hi18v]
      by_cases hij : i' = j.val
      · subst hij
        simp only [if_true, if_neg (show ¬ (j.val = slots.val + j.val) by omega)]
        exact ⟨hgram', hre', him'⟩
      · simp only [if_neg hij, if_neg (show ¬ (i' = slots.val + j.val) by omega),
          if_neg (show ¬ (slots.val + i' = j.val) by omega)]
        have hii : ¬ (slots.val + i' = slots.val + j.val) := by omega
        simp only [if_neg hii]
        exact hvals i' (by omega)
    · rw [UScalar.val_or, fromU32Bool_val, ne_eq, Nat.or_eq_zero_iff, not_and_or, ← ne_eq, ← ne_eq, hbad]
      constructor
      · rintro (⟨i', hi', hb⟩ | hb)
        · exact ⟨i', by omega, hb⟩
        · refine ⟨j.val, by omega, ?_⟩
          cases h : (slotOut S real.val j.val).bad
          · rw [h] at hb; simp at hb
          · rfl
      · rintro ⟨i', hi', hb⟩
        by_cases hij : i' = j.val
        · subst hij; right; rw [hb]; simp
        · left; exact ⟨i', by omega, hb⟩
  · rename_i hjs
    simp only [WP.spec_ok]
    have : j.val = slots.val := by scalar_tac
    rw [this] at hvals hbad hj
    exact ⟨hj, hdl, hrl, hvals, hbad⟩

theorem evaluate_loop_triple (S : Slice Slot) (real : Slice (Std.Array Std.U32 3#usize))
    (slots : Std.Usize) (hSl : S.length = slots.val) (hRl : real.length = slots.val)
    (diag roots : Slice Std.I128) (hd : diag.length = slots.val) (hr : roots.length = 2 * slots.val) :
    preparation.strict_spectrum.evaluate_loop diag roots real slots S 0#u32 0#usize ⦃ y =>
      evInv S real.val slots.val y.1 y.2.1 y.2.2 slots.val ⦄ := by
  unfold preparation.strict_spectrum.evaluate_loop
  apply loop.spec_decr_nat (fun x => slots.val - x.2.2.2.val)
    (fun x => evInv S real.val slots.val x.1 x.2.1 x.2.2.1 x.2.2.2.val)
  · rintro ⟨dg, rt, bd, j⟩ hinv
    dsimp only
    refine WP.spec_mono (evaluate_body_triple S real slots hSl hRl dg rt bd j hinv) ?_
    intro r hr; cases r <;> exact hr
  · refine ⟨by simp, hd, hr, ?_, ?_⟩
    · intro i hi; simp at hi
    · simp

theorem fftDepth_facts (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    1 * 2 ^ (fftDepth n + 4) = n ∧ 2 ^ (fftDepth n + 3) = n / 2 := by
  rcases hn with rfl | rfl <;> decide

theorem log2_facts (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    ∃ L, (L = 7 ∨ L = 8) ∧ 2 ^ (L + 1) = n / 2 ∧ Nat.log2 n = L + 2 := by
  rcases hn with rfl | rfl
  · exact ⟨7, Or.inl rfl, by norm_num, by decide⟩
  · exact ⟨8, Or.inr rfl, by norm_num, by decide⟩

theorem evaluate_triple (gram cross : Slice Std.I32) (diagonal roots : Slice Std.I128)
    (real : Slice (Std.Array Std.U32 3#usize)) (workspace : Slice (Std.Array Std.I128 2#usize)) (n : ℕ)
    (hn : n = 512 ∨ n = 1024) (hg : gram.length = n / 2) (hc : cross.length = n)
    (hd : diagonal.length = n / 2) (hr : roots.length = n) (hreal : real.length = n / 2)
    (hw : workspace.length = n) (hgb : ∀ x ∈ gram.val, |x.val| ≤ 16822) :
    preparation.strict_spectrum.evaluate gram cross diagonal roots real workspace ⦃ res =>
      ∃ (S : Slice Slot) (R : List (Std.Array Std.U32 3#usize)),
        laneOf S = fftTo twiddleTable (readI32 cross) (fftDepth n) 0 1 ∧
        R.map SelfAdjoint.rxV = (List.range (n / 2)).map
          (FalconQ64.Spec.SelfAdjoint.fftSelfAdj selfadjConsts (Nat.log2 n) (readI32 gram)) ∧
        evInv S R (n / 2) res.2.2.1 res.2.2.2.1 res.1 (n / 2) ∧
        res.2.2.2.2.1.length = n / 2 ∧ res.2.2.2.2.2.length = n ⦄ := by
  obtain ⟨hD1, hD2⟩ := fftDepth_facts n hn
  obtain ⟨L, hL, hLn, hlog⟩ := log2_facts n hn
  have hab : ∀ p, |SelfAdjoint.readI32 gram p| ≤ 16822 := by
    intro p
    unfold SelfAdjoint.readI32
    rw [List.getD_eq_getElem?_getD]
    cases h : gram.val[p]? with
    | none => simp
    | some x => exact hgb x (List.mem_of_getElem? h)
  unfold preparation.strict_spectrum.evaluate
  have hs : (Slice.len gram).val = n / 2 := by rw [Slice.len_val]; exact hg
  have hrl : real.length = 2 ^ (L + 1) := by rw [hreal, hLn]
  have hspec := SelfAdjoint.selfadj_fft_triple L hL selfadjConsts (selfadj_reads.mono (by omega) (by
      rcases hL with rfl | rfl <;> norm_num)) (by simp only [selfadjConsts]) (by simp only [selfadjConsts])
      real gram hrl (by rw [hg, hLn]) hab
  generalize selfadjConsts = C at hspec ⊢
  step with hspec as ⟨s1, g1, hs1⟩
  have hs1l : s1.val.length = n / 2 := by
    have := congrArg List.length hs1; simp only [List.length_map, List.length_range] at this; rw [this, hLn]
  obtain ⟨⟨⟨sp, sc⟩, back⟩, hsp, h1, h2, -, -, hback⟩ := FalconQ64.Refine.exists_ok_of_spec
    (core.slice.Slice.split_at_mut.spec workspace (Slice.len gram) (by rw [hw, hs]; omega))
  simp only [hsp, bind_ok, bind_tc_ok]
  simp only at h1 h2 hback
  step with fft_to_triple cross n hn hc (fftDepth n) le_rfl sp sc 0#usize 1#usize hD1 (by decide)
      (by rw [h1, hs, hD2]) (by rw [h2, hw, hD2, hs]; omega) as ⟨sp1, sc1, hsp1l, hsc1l, hlanes⟩
  have hSl : sp1.length = (Slice.len gram).val := by rw [hsp1l, hD2, hs]
  have hRl : s1.length = (Slice.len gram).val := by rw [hs]; exact hs1l
  have hdl : diagonal.length = (Slice.len gram).val := by rw [hs, hd]
  have hrl2 : roots.length = 2 * (Slice.len gram).val := by rw [hs, hr]; omega
  step with evaluate_loop_triple sp1 s1 (Slice.len gram) hSl hRl diagonal roots hdl hrl2 as ⟨dg, rt, bd, hinv⟩
  have hwb := (hback sp1 sc1 (by rw [hSl]) (by rw [hsc1l, hw, hs, ← hD2]; omega)).2
  refine ⟨sp1, s1.val, hlanes, ?_, ?_, hs1l, ?_⟩
  · rw [hs1, hLn, hlog]; rfl
  · rw [hs] at hinv; exact hinv
  · rw [hwb, hw]

theorem rx_getD (R : List (Std.Array Std.U32 3#usize)) (D : ℕ → ℤ) (m : ℕ)
    (h : R.map SelfAdjoint.rxV = (List.range m).map D) (j : ℕ) (hj : j < m) :
    SelfAdjoint.rxV (R.getD j (Std.Array.repeat 3#usize 0#u32)) = D j := by
  have hl : R.length = m := by simpa using congrArg List.length h
  rw [← getElem_eq_getD' _ _ _ (by omega)]
  have := List.getElem_of_eq h (by simp; omega : j < (R.map SelfAdjoint.rxV).length)
  simpa using this

theorem slots_evaluate (S : Slice Slot) (R : List (Std.Array Std.U32 3#usize)) (m : ℕ)
    (C : List (ℤ × ℤ)) (D : ℕ → ℤ) (hS : laneOf S = C)
    (hR : R.map SelfAdjoint.rxV = (List.range m).map D) :
    (List.range m).map (fun j => evaluateSlotD (D j) (C.getD j (0, 0))) =
      (List.range m).map (slotOut S R) := by
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  unfold slotOut; rw [rx_getD R D m hR j hj, hS]

/-- `strict_spectrum.rs::evaluate` computes `Spec.Spectrum.evaluate` with the extracted
tables. `hgb` keeps pass 1 of `selfadj_fft` inside its checked `i32` additions; the Gram words of
`gram_coefficients` satisfy it (`Math.Gram.gramA_abs_le`). -/
theorem evaluate_spec (gram cross : Slice Std.I32) (diagonal roots : Slice Std.I128)
    (real : Slice (Std.Array Std.U32 3#usize)) (workspace : Slice (Std.Array Std.I128 2#usize)) (n : ℕ)
    (hn : n = 512 ∨ n = 1024) (hg : gram.length = n / 2) (hc : cross.length = n)
    (hd : diagonal.length = n / 2) (hr : roots.length = n) (hreal : real.length = n / 2)
    (hw : workspace.length = n) (hgb : ∀ x ∈ gram.val, |x.val| ≤ 16822) :
    ∃ bad g' d r real' ws', preparation.strict_spectrum.evaluate gram cross diagonal roots real workspace =
        ok (bad, g', d, r, real', ws') ∧
      (bad.val ≠ 0 ↔ (evaluate twiddleTable selfadjConsts n (Nat.log2 n) (readI32 gram)
        (readI32 cross)).bad = true) ∧
      d.val.map (·.val) = (evaluate twiddleTable selfadjConsts n (Nat.log2 n) (readI32 gram)
        (readI32 cross)).diagonal ∧
      r.val.map (·.val) = (evaluate twiddleTable selfadjConsts n (Nat.log2 n) (readI32 gram)
        (readI32 cross)).roots ∧
      real'.length = n / 2 ∧ ws'.length = n := by
  obtain ⟨⟨bad, g', dg, rt, real', ws'⟩, h, S, R, hS, hR, hinv, hl1, hl2⟩ := FalconQ64.Refine.exists_ok_of_spec
    (evaluate_triple gram cross diagonal roots real workspace n hn hg hc hd hr hreal hw hgb)
  obtain ⟨_, hdl, hrl, hvals, hbad⟩ := hinv
  have hsl := slots_evaluate S R (n / 2) _ _ hS hR
  refine ⟨bad, g', dg, rt, real', ws', h, ?_, ?_, ?_, hl1, hl2⟩
  · show _ ↔ ((List.range (n / 2)).map (fun j => evaluateSlotD
      (FalconQ64.Spec.SelfAdjoint.fftSelfAdj selfadjConsts (Nat.log2 n) (readI32 gram) j)
      ((fftTo twiddleTable (readI32 cross) (fftDepth n) 0 1).getD j (0, 0)))).any (·.bad) = true
    rw [hsl, hbad]
    constructor
    · rintro ⟨i, hi, hb⟩
      exact List.any_eq_true.2 ⟨slotOut S R i, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩, hb⟩
    · intro h
      obtain ⟨x, hx, hb⟩ := List.any_eq_true.1 h
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact ⟨i, List.mem_range.1 hi, hb⟩
  · show _ = ((List.range (n / 2)).map (fun j => evaluateSlotD
      (FalconQ64.Spec.SelfAdjoint.fftSelfAdj selfadjConsts (Nat.log2 n) (readI32 gram) j)
      ((fftTo twiddleTable (readI32 cross) (fftDepth n) 0 1).getD j (0, 0)))).map (·.gram)
    rw [hsl, List.map_map]
    apply List.ext_getElem
    · rw [List.length_map, List.length_map, List.length_range]; exact hdl
    · intro i h1 h2
      have hi : i < n / 2 := by rw [List.length_map, List.length_range] at h2; exact h2
      rw [List.getElem_map, List.getElem_map, List.getElem_range, getElem_eq_getD' _ _ 0#i128]
      rw [Function.comp_apply]
      exact (hvals i hi).1
  · show _ = ((List.range (n / 2)).map (fun j => evaluateSlotD
      (FalconQ64.Spec.SelfAdjoint.fftSelfAdj selfadjConsts (Nat.log2 n) (readI32 gram) j)
      ((fftTo twiddleTable (readI32 cross) (fftDepth n) 0 1).getD j (0, 0)))).map (·.re) ++
      ((List.range (n / 2)).map (fun j => evaluateSlotD
      (FalconQ64.Spec.SelfAdjoint.fftSelfAdj selfadjConsts (Nat.log2 n) (readI32 gram) j)
      ((fftTo twiddleTable (readI32 cross) (fftDepth n) 0 1).getD j (0, 0)))).map (·.im)
    rw [hsl, List.map_map, List.map_map]
    have hrl' : rt.val.length = 2 * (n / 2) := hrl
    apply List.ext_getElem
    · rw [List.length_map, List.length_append, List.length_map, List.length_map, List.length_range, hrl']; omega
    · intro i h1 h2
      have hi1 : i < 2 * (n / 2) := by rw [List.length_map, hrl'] at h1; exact h1
      rw [List.getElem_map, getElem_eq_getD' _ _ 0#i128]
      by_cases hi : i < n / 2
      · rw [List.getElem_append_left (by rw [List.length_map, List.length_range]; exact hi),
          List.getElem_map, List.getElem_range]
        rw [Function.comp_apply]
        exact (hvals i hi).2.1
      · rw [List.getElem_append_right (by rw [List.length_map, List.length_range]; omega),
          List.getElem_map, List.getElem_range]
        rw [List.length_map, List.length_range]
        have := (hvals (i - n / 2) (by omega)).2.2
        rw [show n / 2 + (i - n / 2) = i by omega] at this
        rw [Function.comp_apply]
        exact this

end FalconQ64.Refine.Spectrum
