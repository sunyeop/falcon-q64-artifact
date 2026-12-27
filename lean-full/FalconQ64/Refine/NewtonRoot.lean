/-
Refinement of the Newton root division of `preparation::strict_spectrum`:
`root_reciprocal` (normalization, seed `SEED_48_17 − R(t · 32/17)` with `SEED_32_17_FRACTION`, five
Newton steps in the `while` loop) and `round_root`, against `Spec.Spectrum.newtonPrepare` and
`Spec.Spectrum.newtonRoundRoot`.

Rust: `preparation/strict_spectrum.rs` (`root_reciprocal`, `round_root`, `RootReciprocal`).
Math: `Math/NewtonRoot.lean` (word ranges `iterate_ranges`, `final_range`; error `newton_root_err`).

Range hypotheses: an admitted diagonal word `16 · 2^64 < D < 2^88`. Then `e ∈ [5, 24]`,
`t ∈ [2^63, 2^64)`, every iterate satisfies `0 < X < 2^66` and `|2^64 − R(X t)| < 2^60`, so the
signed 64-bit decoding of `1 − R(x t)` is exact and no checked operation overflows; the final word
is at most `2^65 + 4` (high limb `≤ 2`). `round_root` accepts every `i128` cross word.
-/
import FalconQ64.Generated.Funs
import FalconQ64.Spec.Spectrum
import FalconQ64.Math.NewtonRoot
import FalconQ64.Refine.Scalar

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.NewtonRoot

open falcon_scalar FalconQ64.Spec FalconQ64.Spec.Spectrum
/-! ### Word arithmetic of `root_reciprocal` and `round_root` -/

theorem nr_prod_split (X T : ℕ) :
    X / 2 ^ 64 * T + (X % 2 ^ 64 * T + 2 ^ 63) / 2 ^ 64 = (X * T + 2 ^ 63) / 2 ^ 64 := by
  have h := Nat.div_add_mod X (2 ^ 64)
  conv_rhs => rw [← h]
  rw [show (2 ^ 64 * (X / 2 ^ 64) + X % 2 ^ 64) * T + 2 ^ 63 =
      (X % 2 ^ 64 * T + 2 ^ 63) + (X / 2 ^ 64 * T) * 2 ^ 64 by ring,
    Nat.add_mul_div_right _ _ (by positivity)]
  ring

theorem nr_roundWord_nat (z : ℕ) : roundWord (z : ℤ) = (((z + 2 ^ 63) / 2 ^ 64 : ℕ) : ℤ) := by
  unfold roundWord; push_cast; rfl

/-- The signed 64-bit decoding of `0 − (Y mod 2^64)` is `2^64 − Y`. -/
theorem nr_decode (Y : ℕ) (h : |(2 : ℤ) ^ 64 - Y| < 2 ^ 60) :
    wrapSub 64 0 (Y % 2 ^ 64) < 2 ^ 64 ∧
      ((wrapSub 64 0 (Y % 2 ^ 64) : ℕ) : ℤ) = ((2 : ℤ) ^ 64 - Y) % 2 ^ 64 ∧
      asSigned 64 (wrapSub 64 0 (Y % 2 ^ 64)) = 2 ^ 64 - Y ∧
      wrapSub 64 0 (wrapSub 64 0 (Y % 2 ^ 64) / 2 ^ 63) = (if (2 : ℤ) ^ 64 - Y < 0 then 2 ^ 64 - 1 else 0) := by
  rw [abs_lt] at h
  obtain ⟨h1, h2⟩ := h
  unfold wrapSub asSigned
  simp only [show 64 - 1 = 63 from rfl]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · split_ifs <;> omega
  · split_ifs <;> omega

/-- `asSigned 128` of `(dv · low − [Δ < 0] low · 2^64) mod 2^128` is `Δ · low` (the signed product of
a 64-bit word `dv = Δ mod 2^64` by an unsigned limb). -/
theorem nr_signed_mul (low : ℕ) (hl : low < 2 ^ 64) (Δ : ℤ) (hΔ1 : -2 ^ 63 ≤ Δ) (hΔ2 : Δ < 2 ^ 63)
    (dv m : ℕ) (hdv : (dv : ℤ) = Δ % 2 ^ 64) (hm : m = if Δ < 0 then 2 ^ 64 - 1 else 0) :
    asSigned 128 (wrapSub 128 (dv * low) ((low &&& m) * 2 ^ 64 % 2 ^ 128)) = Δ * low := by
  have hl0 : (0 : ℤ) ≤ low := by positivity
  have hl1 : (low : ℤ) < 2 ^ 64 := by exact_mod_cast hl
  by_cases hneg : Δ < 0
  · rw [ite_eq_left hneg] at hm
    subst hm
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hl]
    have hd : (dv : ℤ) = Δ + 2 ^ 64 := by rw [hdv]; omega
    have hs : low * 2 ^ 64 % 2 ^ 128 = low * 2 ^ 64 := Nat.mod_eq_of_lt (by
      calc low * 2 ^ 64 < 2 ^ 64 * 2 ^ 64 := by gcongr
        _ = 2 ^ 128 := by norm_num)
    rw [hs]
    unfold wrapSub asSigned
    simp only [show 128 - 1 = 127 from rfl]
    have hP : ((dv * low : ℕ) : ℤ) = Δ * low + low * 2 ^ 64 := by push_cast; rw [hd]; ring
    have hb1 : -(2 : ℤ) ^ 127 < Δ * low := by nlinarith
    have hb2 : Δ * low ≤ 0 := by nlinarith
    have hlt : low * 2 ^ 64 < 2 ^ 128 := by
      calc low * 2 ^ 64 < 2 ^ 64 * 2 ^ 64 := by gcongr
        _ = 2 ^ 128 := by norm_num
    split_ifs with hc <;> push_cast [Nat.mod_eq_of_lt hlt] at * <;> omega
  · rw [ite_eq_right hneg] at hm
    subst hm
    simp only [Nat.and_zero, Nat.zero_mul, Nat.zero_mod]
    push Not at hneg
    have hd : (dv : ℤ) = Δ := by rw [hdv]; omega
    have hb : (dv * low : ℕ) < 2 ^ 127 := by
      have : ((dv * low : ℕ) : ℤ) < 2 ^ 127 := by push_cast; rw [hd]; nlinarith
      exact_mod_cast this
    unfold wrapSub asSigned
    simp only [show 128 - 1 = 127 from rfl]
    have hdl : ((dv * low : ℕ) : ℤ) = Δ * low := by push_cast; rw [hd]
    generalize dv * low = P at hb hdl ⊢
    have e : (P + (2 ^ 128 - 0 % 2 ^ 128)) % 2 ^ 128 % 2 ^ 128 = P := by omega
    rw [e, ite_eq_left hb, hdl]

/-- `⌊(Δ low + 2^63)/2^64⌋ + Δ high = R(Δ X)` for `X = high · 2^64 + low`. -/
theorem nr_round_split (Δ : ℤ) (X : ℕ) :
    (Δ * ((X % 2 ^ 64 : ℕ) : ℤ) + 2 ^ 63) / 2 ^ 64 + Δ * ((X / 2 ^ 64 : ℕ) : ℤ) = roundWord (Δ * X) := by
  unfold roundWord
  have h := Nat.div_add_mod X (2 ^ 64)
  have e : Δ * (X : ℤ) + 2 ^ 63 = (Δ * ((X % 2 ^ 64 : ℕ) : ℤ) + 2 ^ 63) + Δ * ((X / 2 ^ 64 : ℕ) : ℤ) * 2 ^ 64 := by
    have : (X : ℤ) = 2 ^ 64 * ((X / 2 ^ 64 : ℕ) : ℤ) + ((X % 2 ^ 64 : ℕ) : ℤ) := by exact_mod_cast h.symm
    rw [this]; ring
  rw [e, Int.add_mul_ediv_right _ _ (by norm_num)]

/-- `⌊W/2^64⌋ low + ⌊((W mod 2^64) low + 2^63)/2^64⌋ + W high = R(W X)` for `X = high · 2^64 + low`. -/
theorem nr_round_root_split (W : ℤ) (low high : ℕ) :
    W / 2 ^ 64 * low + (((W % 2 ^ 64).toNat * low + 2 ^ 63) / 2 ^ 64 : ℕ) + W * high =
      roundWord (W * ((high : ℤ) * 2 ^ 64 + low)) := by
  unfold roundWord
  have h0 : 0 ≤ W % 2 ^ 64 := Int.emod_nonneg _ (by norm_num)
  have hw : W = 2 ^ 64 * (W / 2 ^ 64) + W % 2 ^ 64 := by omega
  have ht : (((W % 2 ^ 64).toNat : ℕ) : ℤ) = W % 2 ^ 64 := Int.toNat_of_nonneg h0
  have e : W * ((high : ℤ) * 2 ^ 64 + low) + 2 ^ 63 =
      ((((W % 2 ^ 64).toNat * low : ℕ) : ℤ) + 2 ^ 63) + (W / 2 ^ 64 * low + W * high) * 2 ^ 64 := by
    rw [Nat.cast_mul, ht]; linear_combination (low : ℤ) * hw
  rw [e, Int.add_mul_ediv_right _ _ (by norm_num)]
  push_cast
  ring

theorem sp_u64_wsub_val (x y : Std.U64) :
    (core.num.U64.wrapping_sub x y).val = wrapSub 64 x.val y.val := by
  have hy := y.hBounds
  simp only [UScalarTy.U64_numBits_eq] at hy
  rw [core.num.U64.wrapping_sub_val_eq]
  unfold wrapSub
  rw [Nat.mod_eq_of_lt hy]
  simp [U64.size, U64.numBits]

theorem sp_u128_wsub_val (x y : Std.U128) :
    (core.num.U128.wrapping_sub x y).val = wrapSub 128 x.val y.val := by
  have hy := y.hBounds
  simp only [UScalarTy.U128_numBits_eq] at hy
  rw [core.num.U128.wrapping_sub_val_eq]
  unfold wrapSub
  rw [Nat.mod_eq_of_lt hy]
  simp [U128.size, U128.numBits]

theorem sp_u128_wadd_val (x y : Std.U128) :
    (core.num.U128.wrapping_add x y).val = (x.val + y.val) % 2 ^ 128 := by
  rw [core.num.U128.wrapping_add_val_eq]; simp [U128.size, U128.numBits]

theorem sp_u64_cast_val (x : Std.U128) : (UScalar.cast UScalarTy.U64 x).val = x.val % 2 ^ 64 := by
  rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]

theorem sp_asSigned128_bmod (w : ℕ) : asSigned 128 w = Int.bmod w (2 ^ 128) := by
  unfold asSigned; rw [Int.bmod_def]; split_ifs <;> push_cast at * <;> omega

theorem sp_asSigned64_bmod (w : ℕ) : asSigned 64 w = Int.bmod w (2 ^ 64) := by
  unfold asSigned; rw [Int.bmod_def]; split_ifs <;> push_cast at * <;> omega

theorem sp_hcast_i128_val (x : Std.U128) : (UScalar.hcast IScalarTy.I128 x).val = asSigned 128 x.val := by
  rw [UScalar.hcast_val_eq, IScalarTy.I128_numBits_eq, sp_asSigned128_bmod]

theorem sp_hcast_i64_val (x : Std.U64) : (UScalar.hcast IScalarTy.I64 x).val = asSigned 64 x.val := by
  rw [UScalar.hcast_val_eq, IScalarTy.I64_numBits_eq, sp_asSigned64_bmod]

theorem sp_hcast_u128_val (x : Std.I128) : (IScalar.hcast UScalarTy.U128 x).val = (x.val % 2 ^ 128).toNat := by
  rw [IScalar.hcast_val_eq]; simp [UScalarTy.U128_numBits_eq]

set_option maxHeartbeats 8000000 in
theorem rr_body_triple (T : ℕ) (hT1 : 2 ^ 63 ≤ T) (hT2 : T < 2 ^ 64) (half t x : Std.U128) (i : Std.I32)
    (ht : t.val = T) (hh : half.val = 2 ^ 63) (k : ℕ) (hik : i.val = k) (hk5 : k ≤ 5)
    (hx : (x.val : ℤ) = (newtonStep T)^[k] (newtonSeed T)) :
    preparation.strict_spectrum.root_reciprocal_loop.body half t x i ⦃ r =>
      match r with
      | .done y => (y.val : ℤ) = (newtonStep T)^[5] (newtonSeed T)
      | .cont p => p.2.val = k + 1 ∧ k + 1 ≤ 5 ∧
          (p.1.val : ℤ) = (newtonStep T)^[k + 1] (newtonSeed T) ⦄ := by
  unfold preparation.strict_spectrum.root_reciprocal_loop.body
  split
  · rename_i hlt
    have hk : i.val < 5 := by scalar_tac
    obtain ⟨r0, r1, r2⟩ := Math.NewtonRoot.iterate_ranges (T : ℤ) (by exact_mod_cast hT1)
      (by exact_mod_cast hT2) k (by omega)
    obtain ⟨s0, s1, -⟩ := Math.NewtonRoot.iterate_ranges (T : ℤ) (by exact_mod_cast hT1)
      (by exact_mod_cast hT2) (k + 1) (by omega)
    rw [← hx] at r0 r1 r2
    set X := x.val with hXdef
    have hX66 : X < 2 ^ 66 := by exact_mod_cast r1
    have hlow : (core.convert.num.FromU128U64.from (UScalar.cast UScalarTy.U64 x)).val = X % 2 ^ 64 := by
      rw [core.convert.num.FromU128U64.from_val_eq, sp_u64_cast_val]
    simp only [lift]
    step as ⟨i2, hi2, _⟩
    have hhigh : (core.convert.num.FromU128U64.from (UScalar.cast UScalarTy.U64 i2)).val = X / 2 ^ 64 := by
      rw [core.convert.num.FromU128U64.from_val_eq, sp_u64_cast_val, hi2, Nat.shiftRight_eq_div_pow]
      exact Nat.mod_eq_of_lt (by omega)
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7, _⟩
    step as ⟨product, hprod⟩
    have hP : product.val = (X * T + 2 ^ 63) / 2 ^ 64 := by
      rw [hprod, hi4, hi7, Nat.shiftRight_eq_div_pow, hi6, hi5, hhigh, hlow, ht, hh, nr_prod_split]
    have hPz : (product.val : ℤ) = roundWord ((X : ℤ) * T) := by
      rw [hP, show ((X : ℤ) * T) = ((X * T : ℕ) : ℤ) by push_cast; ring, nr_roundWord_nat]
    rw [← hPz] at r2
    set Δ : ℤ := 2 ^ 64 - product.val with hΔ
    obtain ⟨dlt, ddv, dsg, dmask⟩ := nr_decode product.val r2
    have hdval : (core.num.U64.wrapping_sub 0#u64 (UScalar.cast UScalarTy.U64 product)).val =
        wrapSub 64 0 (product.val % 2 ^ 64) := by
      rw [sp_u64_wsub_val, sp_u64_cast_val]; rfl
    set d := core.num.U64.wrapping_sub 0#u64 (UScalar.cast UScalarTy.U64 product) with hd
    step as ⟨i9, hi9, _⟩
    have hneg : (core.num.U64.wrapping_sub 0#u64 i9).val = if Δ < 0 then 2 ^ 64 - 1 else 0 := by
      rw [sp_u64_wsub_val, hi9, Nat.shiftRight_eq_div_pow, hdval]; exact dmask
    step as ⟨i11, hi11⟩
    step as ⟨i15, hi15, _⟩
    step as ⟨i17, hi17, _⟩
    have hΔ1 : -2 ^ 60 < Δ ∧ Δ < 2 ^ 60 := abs_lt.1 r2
    have hpv : (UScalar.hcast IScalarTy.I128 (core.num.U128.wrapping_sub i11 i15)).val =
        Δ * ((X % 2 ^ 64 : ℕ) : ℤ) := by
      rw [sp_hcast_i128_val, sp_u128_wsub_val, hi11, hi15]
      simp only [core.convert.num.FromU128U64.from_val_eq, UScalar.val_and, sp_u64_cast_val, hdval, hneg,
        Nat.shiftLeft_eq, Nat.mod_mod, U128.size, U128.numBits]
      exact nr_signed_mul _ (Nat.mod_lt _ (by norm_num)) Δ (by linarith) (by linarith) _ _ ddv rfl
    have hi17v : i17.val = 2 ^ 63 := by rw [hi17]; norm_num [Int.bmod, Int.shiftLeft_eq, I128.size, I128.numBits]
    have hlow0 : (0 : ℤ) ≤ ((X % 2 ^ 64 : ℕ) : ℤ) := by positivity
    have hlow1 : ((X % 2 ^ 64 : ℕ) : ℤ) < 2 ^ 64 := by exact_mod_cast Nat.mod_lt _ (by norm_num)
    have hpb : -2 ^ 124 < Δ * ((X % 2 ^ 64 : ℕ) : ℤ) ∧ Δ * ((X % 2 ^ 64 : ℕ) : ℤ) < 2 ^ 124 := by
      constructor <;> nlinarith
    step as ⟨i18, hi18⟩
    step as ⟨i19, hi19, _⟩
    have hdi : (core.convert.num.FromI128I64.from (UScalar.hcast IScalarTy.I64 d)).val = Δ := by
      simp only [core.convert.num.FromI128I64.from_val_eq, sp_hcast_i64_val, hdval]; exact dsg
    have hhi : (UScalar.hcast IScalarTy.I128 (core.convert.num.FromU128U64.from (UScalar.cast UScalarTy.U64 i2))).val =
        ((X / 2 ^ 64 : ℕ) : ℤ) := by
      rw [sp_hcast_i128_val, hhigh]
      unfold asSigned; rw [Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
    have hhb : ((X / 2 ^ 64 : ℕ) : ℤ) < 4 := by
      have : X / 2 ^ 64 < 4 := by omega
      exact_mod_cast this
    have hqb : -2 ^ 62 < Δ * ((X / 2 ^ 64 : ℕ) : ℤ) ∧ Δ * ((X / 2 ^ 64 : ℕ) : ℤ) < 2 ^ 62 := by
      constructor <;> nlinarith [show (0 : ℤ) ≤ ((X / 2 ^ 64 : ℕ) : ℤ) by positivity]
    step as ⟨i23, hi23⟩
    have hi19v : i19.val = (Δ * ((X % 2 ^ 64 : ℕ) : ℤ) + 2 ^ 63) / 2 ^ 64 := by
      rw [hi19, Int.shiftRight_eq_div_pow, hi18, hpv, hi17v]; norm_num
    have hi23v : i23.val = Δ * ((X / 2 ^ 64 : ℕ) : ℤ) := by rw [hi23, hdi, hhi]
    have hsb : -2 ^ 62 < i19.val ∧ i19.val < 2 ^ 62 := by
      rw [hi19v]; constructor <;> omega
    step as ⟨stp, hstp⟩
    step as ⟨i25, hi25⟩
    have hstpv : stp.val = roundWord (Δ * X) := by rw [hstp, hi19v, hi23v, nr_round_split]
    have hnext : (newtonStep T)^[k + 1] (newtonSeed T) = (X : ℤ) + stp.val := by
      rw [Function.iterate_succ_apply', ← hx, hstpv]
      unfold newtonStep; rw [hΔ, hPz]
    rw [hnext] at s0 s1
    have hx1 : (core.num.U128.wrapping_add x (IScalar.hcast UScalarTy.U128 stp)).val = X + stp.val := by
      rw [sp_u128_wadd_val, sp_hcast_u128_val]
      have h0 : (0 : ℤ) ≤ stp.val % 2 ^ 128 := Int.emod_nonneg _ (by norm_num)
      have : (((X + (stp.val % 2 ^ 128).toNat) % 2 ^ 128 : ℕ) : ℤ) = X + stp.val := by
        push_cast [Int.toNat_of_nonneg h0]
        omega
      exact_mod_cast this
    have hi25v : i25.val = i.val + 1 := by rw [hi25]
    refine ⟨by omega, by omega, ?_⟩
    show ((core.num.U128.wrapping_add x (IScalar.hcast UScalarTy.U128 stp)).val : ℤ) = _
    rw [hx1, hnext]
  · rename_i hge
    have : k = 5 := by scalar_tac
    simp only [WP.spec_ok]
    subst this
    exact hx

theorem nr_lz_val (w : Std.U64) :
    (core.num.U64.leading_zeros w).val = TreeNode.leadingZeros64 w.val := by
  have hw := w.hBounds
  simp only [UScalarTy.U64_numBits_eq] at hw
  unfold core.num.U64.leading_zeros BitVec.leadingZeros TreeNode.leadingZeros64
  by_cases h0 : w.val = 0
  · have : w.bv = 0 := by
      apply BitVec.eq_of_toNat_eq; exact h0.trans (by decide)
    simp [this, UScalar.val]
  · have : w.bv ≠ 0 := by
      intro h; apply h0; simp [UScalar.val, h]
    simp only [this, h0, ite_false]
    simp only [UScalar.val]
    apply Nat.mod_eq_of_lt
    simp only [UScalarTy.U32_numBits_eq]
    omega

theorem nr_hcast64_val (x : Std.I128) : (IScalar.hcast UScalarTy.U64 x).val = asUnsigned 64 x.val := by
  rw [IScalar.hcast_val_eq]; unfold asUnsigned; simp [UScalarTy.U64_numBits_eq]

theorem nr_asSigned128_small (w : ℕ) (h : w < 2 ^ 127) : asSigned 128 w = w := by
  unfold asSigned
  simp only [show 128 - 1 = 127 from rfl]
  rw [Nat.mod_eq_of_lt (by omega), ite_eq_left h]

theorem nr_i128_from_u64_triple (x : Std.U64) :
    I128.Insts.CoreConvertFromU64.from x ⦃ r => r.val = x.val ⦄ := by
  simp only [I128.Insts.CoreConvertFromU64.from, WP.spec_ok]
  rw [UScalar.hcast_val_eq, IScalarTy.I128_numBits_eq, ← sp_asSigned128_bmod]
  apply nr_asSigned128_small
  have := x.hBounds; simp only [UScalarTy.U64_numBits_eq] at this; omega

theorem rr_loop_triple (T : ℕ) (hT1 : 2 ^ 63 ≤ T) (hT2 : T < 2 ^ 64) (half t x : Std.U128)
    (ht : t.val = T) (hh : half.val = 2 ^ 63) (hx : (x.val : ℤ) = newtonSeed T) :
    preparation.strict_spectrum.root_reciprocal_loop half t x 0#i32 ⦃ y =>
      (y.val : ℤ) = (newtonStep T)^[5] (newtonSeed T) ⦄ := by
  unfold preparation.strict_spectrum.root_reciprocal_loop
  apply loop.spec_decr_nat (fun (p : Std.U128 × Std.I32) => (5 - p.2.val).toNat)
    (fun (p : Std.U128 × Std.I32) => ∃ k : ℕ, p.2.val = (k : ℤ) ∧ k ≤ 5 ∧
      (p.1.val : ℤ) = (newtonStep T)^[k] (newtonSeed T))
  · rintro ⟨x1, i1⟩ ⟨k, hik, hk5, hx1⟩
    refine WP.spec_mono (rr_body_triple T hT1 hT2 half t x1 i1 ht hh k hik hk5 hx1) ?_
    intro r hr
    cases r with
    | done y => exact hr
    | cont p =>
      obtain ⟨h1, h2, h3⟩ := hr
      refine ⟨⟨k + 1, h1, h2, h3⟩, ?_⟩
      show (5 - p.2.val).toNat < (5 - i1.val).toNat
      rw [h1, hik]; omega
  · have h0 : (0#i32).val = 0 := by simp
    refine ⟨0, by rw [h0]; rfl, le_of_lt (by norm_num), ?_⟩
    rw [Function.iterate_zero_apply]; exact hx

theorem rr_log_shift (m : ℕ) (h1 : 16 ≤ m) (h2 : m < 2 ^ 24) :
    64 - TreeNode.leadingZeros64 m = Nat.log2 m + 1 := by
  have hm0 : m ≠ 0 := by omega
  have hl : Nat.log2 m < 24 := by
    by_contra h; push Not at h
    have := Nat.log2_self_le hm0
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) h
    omega
  unfold TreeNode.leadingZeros64
  rw [ite_eq_right hm0, ← Nat.log2_eq_log_two]
  omega

set_option maxHeartbeats 4000000 in
/-- `root_reciprocal(D)` with the shift `e` and the normalized word `T = ⌊D / 2^e⌋` as parameters. -/
theorem root_reciprocal_aux (D : Std.U128) (e T : ℕ) (hm1 : 16 ≤ D.val / 2 ^ 64)
    (hm2 : D.val / 2 ^ 64 < 2 ^ 24) (hls : 64 - TreeNode.leadingZeros64 (D.val / 2 ^ 64) = e)
    (hT : D.val / 2 ^ e = T) (e1 : 5 ≤ e) (e2 : e ≤ 24) (e3 : 2 ^ 63 ≤ T) (e4 : T < 2 ^ 64) :
    preparation.strict_spectrum.root_reciprocal D ⦃ r =>
      r.shift.val = e ∧ r.high.val * 2 ^ 64 + r.low.val = (newtonStep (T : ℤ))^[5] (newtonSeed T) ∧
      r.high.val ≤ 2 ⦄ := by
  unfold preparation.strict_spectrum.root_reciprocal
  simp only [lift]
  step as ⟨half, hhalf0, _⟩
  have hhalf : half.val = 2 ^ 63 := by rw [hhalf0]; norm_num [Nat.shiftLeft_eq, U128.size, U128.numBits]
  step as ⟨i, hi, _⟩
  have hi1 : (UScalar.cast UScalarTy.U64 i).val = D.val / 2 ^ 64 := by
    rw [sp_u64_cast_val, hi, Nat.shiftRight_eq_div_pow]; exact Nat.mod_eq_of_lt (by omega)
  have hlz : (core.num.U64.leading_zeros (UScalar.cast UScalarTy.U64 i)).val = 64 - e := by
    rw [nr_lz_val, hi1]
    have hle : TreeNode.leadingZeros64 (D.val / 2 ^ 64) ≤ 64 := by
      unfold TreeNode.leadingZeros64; split_ifs <;> omega
    omega
  step as ⟨shift, hshift⟩
  have hsv : shift.val = e := by rw [hshift, hlz]; omega
  step as ⟨i3, hi3, _⟩
  have ht : (core.convert.num.FromU128U64.from (UScalar.cast UScalarTy.U64 i3)).val = T := by
    rw [core.convert.num.FromU128U64.from_val_eq, sp_u64_cast_val, hi3, Nat.shiftRight_eq_div_pow, hsv, hT]
    exact Nat.mod_eq_of_lt e4
  generalize core.convert.num.FromU128U64.from (UScalar.cast UScalarTy.U64 i3) = t at ht ⊢
  have hk : (core.convert.num.FromU128U64.from preparation.strict_spectrum.SEED_32_17_FRACTION).val =
      16276538888567251426 := by
    rw [core.convert.num.FromU128U64.from_val_eq]
    unfold preparation.strict_spectrum.SEED_32_17_FRACTION; rfl
  generalize core.convert.num.FromU128U64.from preparation.strict_spectrum.SEED_32_17_FRACTION = kw at hk ⊢
  have hK48 : preparation.strict_spectrum.SEED_48_17.val = 52084924443415204563 := by
    unfold preparation.strict_spectrum.SEED_48_17; rfl
  generalize preparation.strict_spectrum.SEED_48_17 = sw at hK48 ⊢
  have hprod : t.val * kw.val ≤ 340282366920938463426481119284349108225 := by
    rw [ht, hk]; omega
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  step as ⟨i8, hi8, _⟩
  have hi8v : i8.val = (T * 16276538888567251426 + 2 ^ 63) / 2 ^ 64 := by
    rw [hi8, Nat.shiftRight_eq_div_pow, hi7, hi6, ht, hk, hhalf]
  have hi8b : i8.val < 2 ^ 64 := by rw [hi8v]; omega
  step as ⟨i9, hi9⟩
  have hi9v : i9.val = T + (T * 16276538888567251426 + 2 ^ 63) / 2 ^ 64 := by rw [hi9, ht, hi8v]
  have hle : i9.val ≤ sw.val := by rw [hi9v, hK48]; omega
  step as ⟨x, hx⟩
  have hseed : (x.val : ℤ) = newtonSeed T := by
    rw [hx, hK48, hi9v]
    unfold newtonSeed roundWord
    rw [Math.NewtonRoot.newtonK32_eq, Math.NewtonRoot.newtonK48_eq]
    have e5 : (34723282962276803042 : ℤ) * T + 2 ^ 63 =
        ((T * 16276538888567251426 + 2 ^ 63 : ℕ) : ℤ) + (T : ℤ) * 2 ^ 64 := by
      push_cast; ring
    rw [e5, Int.add_mul_ediv_right _ _ (by norm_num)]
    have hle' : T + (T * 16276538888567251426 + 2 ^ 63) / 2 ^ 64 ≤ 52084924443415204563 := by omega
    rw [Nat.cast_sub hle']
    push_cast
    ring
  step with rr_loop_triple T (by omega) e4 half t x ht hhalf hseed as ⟨x1, hx1⟩
  step as ⟨i11, hi11, _⟩
  obtain ⟨f0, f1⟩ := Math.NewtonRoot.final_range (T : ℤ) (by exact_mod_cast e3) (by exact_mod_cast e4)
  rw [← hx1] at f0 f1
  have hX : x1.val ≤ 2 ^ 65 + 4 := by exact_mod_cast f1
  have h3 : x1.val < 3 * 2 ^ 64 := lt_of_le_of_lt hX (by norm_num)
  have hq : x1.val / 2 ^ 64 ≤ 2 := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by positivity)).2 h3)
  have hhv : (UScalar.cast UScalarTy.U64 i11).val = x1.val / 2 ^ 64 := by
    rw [sp_u64_cast_val, hi11, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt hq (by norm_num))
  refine ⟨hsv, ?_, by rw [hhv]; exact hq⟩
  rw [hhv, sp_u64_cast_val, ← hx1]
  have e6 : x1.val / 2 ^ 64 * 2 ^ 64 + x1.val % 2 ^ 64 = x1.val := Nat.div_add_mod' _ _
  exact_mod_cast e6

/-- `root_reciprocal(D)` is `newtonPrepare D`: the shift `e`, and the reciprocal word split into its
two limbs (high limb at most `2`). -/
theorem root_reciprocal_triple (D : Std.U128) (h1 : 16 * 2 ^ 64 < D.val) (h2 : D.val < 2 ^ 88) :
    preparation.strict_spectrum.root_reciprocal D ⦃ r =>
      r.shift.val = (newtonPrepare D.val).e ∧
      (r.high.val : ℤ) * 2 ^ 64 + r.low.val = (newtonPrepare D.val).x ∧ r.high.val ≤ 2 ∧
      5 ≤ r.shift.val ∧ r.shift.val ≤ 24 ⦄ := by
  have hm1 : 16 ≤ D.val / 2 ^ 64 := by rw [Nat.le_div_iff_mul_le (by positivity)]; omega
  have hm2 : D.val / 2 ^ 64 < 2 ^ 24 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc D.val < 2 ^ 88 := h2
      _ = 2 ^ 24 * 2 ^ 64 := by norm_num
  obtain ⟨e1, e2, e3, e4⟩ := Math.NewtonRoot.shift_facts D.val h1 h2
  have h := root_reciprocal_aux D _ _ hm1 hm2 (rr_log_shift _ hm1 hm2) rfl e1 e2 e3 e4
  refine WP.spec_mono h ?_
  rintro r ⟨r1, r2, r3⟩
  refine ⟨r1, ?_, r3, by rw [r1]; exact e1, by rw [r1]; exact e2⟩
  exact_mod_cast r2

set_option maxHeartbeats 4000000 in
/-- `round_root(cross, r)` is `newtonRoundRoot` of the reciprocal word `high · 2^64 + low`. -/
theorem round_root_triple (cross : Std.I128) (r : preparation.strict_spectrum.RootReciprocal)
    (hs1 : 5 ≤ r.shift.val) (hs2 : r.shift.val ≤ 24) (hh : r.high.val ≤ 2) :
    preparation.strict_spectrum.round_root cross r ⦃ v =>
      v.val = newtonRoundRoot cross.val ⟨(r.high.val : ℤ) * 2 ^ 64 + r.low.val, r.shift.val⟩ ⦄ := by
  have hc : -2 ^ 127 ≤ cross.val ∧ cross.val < 2 ^ 127 := by
    have := cross.hBounds; simp only [IScalarTy.I128_numBits_eq] at this; norm_num at this ⊢; exact this
  unfold preparation.strict_spectrum.round_root
  simp only [lift]
  step as ⟨w, hw, _⟩
  set W := cross.val / 2 ^ r.shift.val with hWdef
  have hwv : w.val = W := by rw [hw, Int.shiftRight_eq_div_pow]; push_cast; rfl
  have hE : (32 : ℤ) ≤ 2 ^ r.shift.val := by
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hs1
    exact_mod_cast (show 32 ≤ 2 ^ r.shift.val by simpa using this)
  have hW1 : -2 ^ 122 ≤ W := by
    rw [hWdef, Int.le_ediv_iff_mul_le (by positivity)]
    linarith [hc.1]
  have hW2 : W < 2 ^ 122 := by
    rw [hWdef, Int.ediv_lt_iff_lt_mul (by positivity)]
    linarith [hc.2]
  step as ⟨i, hi, _⟩
  step as ⟨i1, hi1, _⟩
  have hiv : i.val = W / 2 ^ 64 := by rw [hi, hwv, Int.shiftRight_eq_div_pow]; push_cast; rfl
  have hi1v : i1.val = if W < 0 then -1 else 0 := by
    rw [hi1, hwv, Int.shiftRight_eq_div_pow]
    push_cast
    split_ifs <;> omega
  have hlow := r.low.hBounds
  simp only [UScalarTy.U64_numBits_eq] at hlow
  set low := r.low.val with hlowdef
  set Δ := W / 2 ^ 64 with hΔ
  have hΔ1 : -2 ^ 58 ≤ Δ ∧ Δ < 2 ^ 58 := by constructor <;> omega
  have hwh : (IScalar.hcast UScalarTy.U64 i).val = (Δ % 2 ^ 64).toNat := by
    rw [nr_hcast64_val, hiv]; rfl
  have hwhb : (IScalar.hcast UScalarTy.U64 i).val < 2 ^ 64 := by
    have := (IScalar.hcast UScalarTy.U64 i).hBounds; simpa using this
  have hmul : (IScalar.hcast UScalarTy.U64 i).val * low < 2 ^ 128 := by
    calc _ < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt hwhb hlow
      _ = 2 ^ 128 := by norm_num
  step as ⟨i4, hi4⟩
  step as ⟨i7, hi7, _⟩
  have hneg : (IScalar.hcast UScalarTy.U64 i1).val = if Δ < 0 then 2 ^ 64 - 1 else 0 := by
    rw [nr_hcast64_val, hi1v]
    have : (Δ < 0) ↔ (W < 0) := by constructor <;> intro h <;> omega
    by_cases h : W < 0
    · rw [ite_eq_left h, ite_eq_left (this.2 h)]; rfl
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (this.1 h'))]; rfl
  have hmid : (UScalar.hcast IScalarTy.I128 (core.num.U128.wrapping_sub i4 i7)).val = Δ * low := by
    rw [sp_hcast_i128_val, sp_u128_wsub_val, hi4, hi7]
    simp only [core.convert.num.FromU128U64.from_val_eq, UScalar.val_and, hneg, Nat.shiftLeft_eq,
      U128.size, U128.numBits]
    apply nr_signed_mul _ hlow Δ (by omega) (by omega) _ _ _ rfl
    rw [hwh, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  have hwl : (IScalar.hcast UScalarTy.U64 w).val = (W % 2 ^ 64).toNat := by
    rw [nr_hcast64_val, hwv]; rfl
  have hwlb : (IScalar.hcast UScalarTy.U64 w).val < 2 ^ 64 := by
    have := (IScalar.hcast UScalarTy.U64 w).hBounds; simpa using this
  have hmul2 : (IScalar.hcast UScalarTy.U64 w).val * low < 2 ^ 64 * 2 ^ 64 :=
    Nat.mul_lt_mul_of_lt_of_lt hwlb hlow
  step as ⟨i11, hi11⟩
  step as ⟨i12, hi12, _⟩
  have hi12v : i12.val = 2 ^ 63 := by rw [hi12]; norm_num [Nat.shiftLeft_eq, U128.size, U128.numBits]
  step as ⟨i13, hi13⟩
  step as ⟨bottom, hbottom, _⟩
  have hbv : bottom.val = ((W % 2 ^ 64).toNat * low + 2 ^ 63) / 2 ^ 64 := by
    rw [hbottom, Nat.shiftRight_eq_div_pow, hi13, hi11, hi12v,
      core.convert.num.FromU128U64.from_val_eq, core.convert.num.FromU128U64.from_val_eq, hwl]
  have ha64 : (W % 2 ^ 64).toNat < 2 ^ 64 := by rw [← hwl]; exact hwlb
  have hab : (W % 2 ^ 64).toNat * low ≤ 340282366920938463426481119284349108225 :=
    le_trans (Nat.mul_le_mul (Nat.le_pred_of_lt ha64) (Nat.le_pred_of_lt hlow)) (by norm_num)
  have hbb : bottom.val < 2 ^ 64 := by rw [hbv]; omega
  have hb14 : (UScalar.hcast IScalarTy.I128 bottom).val = bottom.val := by
    rw [sp_hcast_i128_val]; exact nr_asSigned128_small _ (by omega)
  have hlowz : (0 : ℤ) ≤ low := by positivity
  have hlowz2 : (low : ℤ) < 2 ^ 64 := by exact_mod_cast hlow
  have hmb : -2 ^ 122 < Δ * low ∧ Δ * low < 2 ^ 122 := by constructor <;> nlinarith
  step as ⟨i15, hi15⟩
  step with nr_i128_from_u64_triple r.high as ⟨i16, hi16⟩
  have hhz : (r.high.val : ℤ) ≤ 2 := by exact_mod_cast hh
  have hhz0 : (0 : ℤ) ≤ r.high.val := by positivity
  have hwb : -2 ^ 124 < W * r.high.val ∧ W * r.high.val < 2 ^ 124 := by constructor <;> nlinarith
  step as ⟨i17, hi17⟩
  have hi15v : i15.val = Δ * low + bottom.val := by rw [hi15, hmid, hb14]
  have hi17v : i17.val = W * r.high.val := by rw [hi17, hwv, hi16]
  have hbz : (0 : ℤ) ≤ bottom.val := by positivity
  have hbz2 : (bottom.val : ℤ) < 2 ^ 64 := by exact_mod_cast hbb
  step as ⟨v, hv⟩
  rw [hv, hi15v, hi17v, hbv]
  unfold newtonRoundRoot
  simp only
  rw [← nr_round_root_split]

end FalconQ64.Refine.NewtonRoot
