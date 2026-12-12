/-
Refinement of the node digit of the tree.
Paper: primitive.tex §`app:expansion-division`.
Rust: preparation/arith.rs: `short_seed` (40), `short_newton` (58), `normalized_quotient` (69);
the node digit `normalized_quotient` is `floor(4 z N / 2^128)` with the uncorrected
`z = short_newton(d)`.
Extracted: `Generated/Funs` (`preparation.arith.*`).
Rust test: `normalized_quotient_is_a_close_lower_estimate`.

Pattern of `Refine/Scalar.lean`: Hoare triples `f args ⦃ r => r.val = Spec.g args.val ⦄` stepped with
Aeneas' `step` (after `simp only [lift]` for the pure casts), with the admitted input ranges as the
only hypotheses; returning `ok` includes the absence of every overflow panic of the plain `+ - *`
that `Spec` writes as exact operations. Combined with `Math.quotient_digit_lower` they give the
statement of the Rust doc comment (`normalized_quotient`: a lower estimate within a few units).
The overflow side conditions of `short_seed` use the integer bounds of `Math/Reciprocal.lean`
(`seedE_small`, `seedPoly_range`); those of `normalized_quotient` use `Math.shortNewton_nat`
(`z ≤ 2^63`); `short_newton` only multiplies two `u64` in `u128`.
-/
import FalconQ64.Generated.Funs
import FalconQ64.Spec.Reciprocal
import FalconQ64.Math.Reciprocal
import FalconQ64.Refine.Scalar

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine
open falcon_scalar FalconQ64.Spec FalconQ64.Math

set_option maxHeartbeats 4000000

/-! ### Value lemmas for the extracted word operations -/

theorem u64_not_val (x : Std.U64) : (~~~x).val = 2 ^ 64 - 1 - x.val := by
  simp only [UScalar.val, UScalar.bv_not, BitVec.toNat_not, UScalarTy.U64_numBits_eq]

theorem u128_wsub_val (x y : Std.U128) :
    (core.num.U128.wrapping_sub x y).val = wrapSub 128 x.val y.val := by
  have hy := y.hBounds
  simp only [UScalarTy.U128_numBits_eq] at hy
  rw [core.num.U128.wrapping_sub_val_eq]
  unfold wrapSub
  rw [Nat.mod_eq_of_lt hy]
  simp [U128.size, U128.numBits]

theorem u64_cast_val (x : Std.U128) : (UScalar.cast UScalarTy.U64 x).val = x.val % 2 ^ 64 := by
  rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]

/-! ### `short_seed` -/

theorem seed_int_bounds (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    (-2 ^ 31 < seedE d ∧ seedE d < 2 ^ 31) ∧
    (0 ≤ seedE2 d ∧ seedE2 d < 2 ^ 27) ∧
    (-2 ^ 23 ≤ seedE3 d ∧ seedE3 d ≤ 2 ^ 23) ∧
    (0 ≤ seedE4 d ∧ seedE4 d < 2 ^ 19) ∧
    (-2 ^ 16 ≤ seedFirst d * seedE4 d / 2 ^ 35 ∧ seedFirst d * seedE4 d / 2 ^ 35 ≤ 2 ^ 16) ∧
    (0 < 2 ^ 35 + seedCorrection d ∧ 2 ^ 35 + seedCorrection d < 2 ^ 36) := by
  have hs := abs_lt.mp (seedE_small d h1 h2)
  unfold seedT at hs
  obtain ⟨a, b⟩ := hs
  have E0 : -2 ^ 31 < seedE d := by
    have : ((-2 ^ 31 : ℤ) : ℚ) < (seedE d : ℚ) := by push_cast; linarith
    exact Int.cast_lt.mp this
  have E1 : seedE d < 2 ^ 31 := by
    have : (seedE d : ℚ) < ((2 ^ 31 : ℤ) : ℚ) := by push_cast; linarith
    exact Int.cast_lt.mp this
  have P2 : seedE d * seedE d < 2 ^ 62 := by nlinarith
  have hE2 : seedE2 d = seedE d * seedE d / 2 ^ 35 := rfl
  have F20 : 0 ≤ seedE2 d := Int.ediv_nonneg (mul_self_nonneg _) (by positivity)
  have F21 : seedE2 d < 2 ^ 27 := by rw [hE2]; omega
  have P3a : seedE d * seedE2 d ≤ 2 ^ 58 := by nlinarith
  have P3b : -2 ^ 58 ≤ seedE d * seedE2 d := by nlinarith
  have hE3 : seedE3 d = seedE d * seedE2 d / 2 ^ 35 := rfl
  have P4 : seedE2 d * seedE2 d < 2 ^ 54 := by nlinarith
  have hE4 : seedE4 d = seedE2 d * seedE2 d / 2 ^ 35 := rfl
  have F40 : 0 ≤ seedE4 d := Int.ediv_nonneg (mul_self_nonneg _) (by positivity)
  have F41 : seedE4 d < 2 ^ 19 := by rw [hE4]; omega
  have F3a : -2 ^ 23 ≤ seedE3 d := by rw [hE3]; omega
  have F3b : seedE3 d ≤ 2 ^ 23 := by rw [hE3]; omega
  have hF : seedFirst d = seedE d + seedE2 d + seedE3 d := rfl
  have P5a : seedFirst d * seedE4 d ≤ 2 ^ 51 := by rw [hF]; nlinarith
  have P5b : -2 ^ 51 ≤ seedFirst d * seedE4 d := by rw [hF]; nlinarith
  refine ⟨⟨E0, E1⟩, ⟨F20, F21⟩, ⟨F3a, F3b⟩, ⟨F40, F41⟩, ⟨by omega, by omega⟩,
    seedPoly_range d h1 h2⟩

@[step]
theorem short_seed_triple (d : Std.U64) (h1 : 2 ^ 63 ≤ d.val) :
    preparation.arith.short_seed d ⦃ r => r.val = Spec.shortSeed d.val ⦄ := by
  have h2 : d.val < 2 ^ 64 := by scalar_tac
  obtain ⟨⟨E0, E1⟩, ⟨F20, F21⟩, ⟨F3a, F3b⟩, ⟨F40, F41⟩, ⟨G0, G1⟩, ⟨Y0, Y1⟩⟩ :=
    seed_int_bounds d.val h1 h2
  have hR := seedRoot_range d.val h1 h2
  have hX := seedX_lt d.val h1 h2
  have hxR : d.val / 2 ^ 28 * seedRoot d.val < 2 ^ 57 := by
    have hx : d.val / 2 ^ 28 < 2 ^ 36 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
    calc _ < 2 ^ 36 * 2 ^ 21 := Nat.mul_lt_mul'' hx hR.2
      _ = 2 ^ 57 := by norm_num
  have hEeq := seedE_eq d.val h1 h2
  unfold preparation.arith.short_seed
  step as ⟨i, hi, _⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2, _⟩
  step as ⟨r, hr, _⟩
  step as ⟨x, hx, _⟩
  step as ⟨one, hone, _⟩
  have hrv : r.val = seedRoot d.val := by
    rw [hr, hi2, hi1, hi]; simp only [Nat.shiftRight_eq_div_pow]; rfl
  have hxv : x.val = d.val / 2 ^ 28 := by rw [hx, Nat.shiftRight_eq_div_pow]
  have honev : one.val = 2 ^ 35 := by
    rw [hone]; simp [I64.size, I64.numBits, Int.shiftLeft_eq]
  have hxr : x.val * r.val < 2 ^ 57 := by rw [hxv, hrv]; exact hxR
  step as ⟨i3, hi3⟩ <;> try (scalar_tac; done)
  step as ⟨i4, hi4, _⟩
  have hi4v : i4.val = d.val / 2 ^ 28 * seedRoot d.val / 2 ^ 21 := by
    rw [hi4, hi3, hxv, hrv, Nat.shiftRight_eq_div_pow]
  step as ⟨i5, hi5⟩
  have hi5v : i5.val = ((d.val / 2 ^ 28 * seedRoot d.val / 2 ^ 21 : ℕ) : ℤ) := by
    rw [hi5, UScalar.hcast_val_eq, IScalarTy.I64_numBits_eq, hi4v]
    generalize d.val / 2 ^ 28 * seedRoot d.val / 2 ^ 21 = X at hX ⊢
    apply Int.bmod_eq_of_le_mul_two <;> push_cast <;> omega
  have hev0 : one.val - i5.val = seedE d.val := by rw [honev, hi5v, hEeq]
  have hev1 : -2 ^ 31 < one.val - i5.val ∧ one.val - i5.val < 2 ^ 31 := by rw [hev0]; omega
  step as ⟨e, he⟩ <;> try (scalar_tac; done)
  rw [hev0] at he
  have P2 : e.val * e.val < 2 ^ 62 := by rw [he]; nlinarith
  have P2' : 0 ≤ e.val * e.val := mul_self_nonneg _
  step as ⟨i6, hi6⟩ <;> try (scalar_tac; done)
  step as ⟨e2, he2, _⟩
  have he2v : e2.val = seedE2 d.val := by rw [he2, hi6, he, Int.shiftRight_eq_div_pow]; rfl
  have P3a : e.val * e2.val ≤ 2 ^ 58 := by rw [he, he2v]; nlinarith
  have P3b : -2 ^ 58 ≤ e.val * e2.val := by rw [he, he2v]; nlinarith
  step as ⟨i7, hi7⟩ <;> try (scalar_tac; done)
  step as ⟨e3, he3, _⟩
  have he3v : e3.val = seedE3 d.val := by rw [he3, hi7, he, he2v, Int.shiftRight_eq_div_pow]; rfl
  have P4 : e2.val * e2.val < 2 ^ 54 := by rw [he2v]; nlinarith
  have P4' : 0 ≤ e2.val * e2.val := mul_self_nonneg _
  step as ⟨i8, hi8⟩ <;> try (scalar_tac; done)
  step as ⟨e4, he4, _⟩
  have he4v : e4.val = seedE4 d.val := by rw [he4, hi8, he2v, Int.shiftRight_eq_div_pow]; rfl
  have Q1 : e.val + e2.val < 2 ^ 32 ∧ -2 ^ 32 < e.val + e2.val := by rw [he, he2v]; omega
  step as ⟨i9, hi9⟩ <;> try (scalar_tac; done)
  have Q2 : i9.val + e3.val < 2 ^ 33 ∧ -2 ^ 33 < i9.val + e3.val := by
    rw [hi9, he, he2v, he3v]; omega
  step as ⟨first, hfirst⟩ <;> try (scalar_tac; done)
  have hfv : first.val = seedFirst d.val := by rw [hfirst, hi9, he, he2v, he3v]; rfl
  have Q3 : first.val + e4.val < 2 ^ 34 ∧ -2 ^ 34 < first.val + e4.val := by
    rw [hfv, he4v]; unfold seedFirst; omega
  step as ⟨i10, hi10⟩ <;> try (scalar_tac; done)
  have P5a : first.val * e4.val ≤ 2 ^ 51 := by rw [hfv, he4v]; unfold seedFirst; nlinarith
  have P5b : -2 ^ 51 ≤ first.val * e4.val := by rw [hfv, he4v]; unfold seedFirst; nlinarith
  step as ⟨i11, hi11⟩ <;> try (scalar_tac; done)
  step as ⟨i12, hi12, _⟩
  have hi12v : i12.val = seedFirst d.val * seedE4 d.val / 2 ^ 35 := by
    rw [hi12, hi11, hfv, he4v, Int.shiftRight_eq_div_pow]; rfl
  have Q4 : i10.val + i12.val < 2 ^ 35 ∧ -2 ^ 35 < i10.val + i12.val := by
    rw [hi10, hi12v, hfv, he4v]
    have hFb : -2 ^ 32 < seedFirst d.val ∧ seedFirst d.val < 2 ^ 32 := by unfold seedFirst; omega
    omega
  step as ⟨correction, hcorr⟩ <;> try (scalar_tac; done)
  have hcv : correction.val = seedCorrection d.val := by
    rw [hcorr, hi10, hi12v, hfv, he4v]; rfl
  have Q5 : one.val + correction.val < 2 ^ 36 ∧ 0 < one.val + correction.val := by
    rw [honev, hcv]; omega
  step as ⟨i13, hi13⟩ <;> try (scalar_tac; done)
  have hi13v : i13.val = 2 ^ 35 + seedCorrection d.val := by rw [hi13, honev, hcv]
  step as ⟨i14, hi14⟩
  have hi14v : i14.val = asUnsigned 64 (2 ^ 35 + seedCorrection d.val) := by
    rw [hi14, IScalar.hcast_val_eq, hi13v]; rfl
  have hY : asUnsigned 64 (2 ^ 35 + seedCorrection d.val) < 2 ^ 36 := by
    unfold asUnsigned
    rw [Int.emod_eq_of_lt Y0.le (by omega)]
    omega
  have Q6 : r.val * i14.val < 2 ^ 57 := by
    rw [hrv, hi14v]
    calc _ < 2 ^ 21 * 2 ^ 36 := Nat.mul_lt_mul'' hR.2 hY
      _ = 2 ^ 57 := by norm_num
  step as ⟨i15, hi15⟩ <;> try (scalar_tac; done)
  step as ⟨res, hres, _⟩
  rw [hres, hi15, hrv, hi14v]
  simp only [Nat.shiftLeft_eq, U64.size, U64.numBits]
  rfl

/-! ### `short_newton` -/

@[step]
theorem short_newton_triple (d : Std.U64) (h1 : 2 ^ 63 ≤ d.val) :
    preparation.arith.short_newton d ⦃ r => r.val = Spec.shortNewton d.val ⦄ := by
  unfold preparation.arith.short_newton
  step as ⟨seed, hseed⟩
  simp only [lift]
  simp only [step_simps]
  let* ⟨ i1, i1_post ⟩ ← U128.mul_spec
  let* ⟨ i2, i2_post, i2_post1 ⟩ ← U128.ShiftRight_IScalar_spec
  let* ⟨ i6, i6_post ⟩ ← U128.mul_spec
  let* ⟨ i7, i7_post, i7_post1 ⟩ ← U128.ShiftRight_IScalar_spec
  have hpv : (UScalar.cast UScalarTy.U64 i2).val = preinvProduct d.val := by
    rw [u64_cast_val, i2_post, i1_post]
    simp only [core.convert.num.FromU128U64.from_val_eq, hseed, Nat.shiftRight_eq_div_pow]; rfl
  rw [u64_cast_val, i7_post, i6_post]
  simp only [core.convert.num.FromU128U64.from_val_eq, hseed, u64_not_val, hpv,
    Nat.shiftRight_eq_div_pow]; rfl

/-! ### `normalized_quotient` -/

theorem normalized_quotient_triple (numerator : Std.U128) (divisor : Std.U64)
    (h1 : 2 ^ 63 ≤ divisor.val) :
    preparation.arith.normalized_quotient numerator divisor ⦃ r =>
      r.val = Spec.normalizedQuotient numerator.val divisor.val ⦄ := by
  have h2 : divisor.val < 2 ^ 64 := by scalar_tac
  have hNb : numerator.val < 2 ^ 128 := by scalar_tac
  obtain ⟨hz1, -⟩ := shortNewton_nat divisor.val h1 h2
  have hz63 : shortNewton divisor.val ≤ 2 ^ 63 := by
    by_contra hc
    have : 2 ^ 63 * (2 ^ 63 + 1) ≤ divisor.val * shortNewton divisor.val :=
      Nat.mul_le_mul h1 (by omega)
    omega
  have hhi : numerator.val / 2 ^ 64 < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
  have hlo : numerator.val % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have p1 : shortNewton divisor.val * (numerator.val / 2 ^ 64) ≤ 2 ^ 63 * (2 ^ 64 - 1) :=
    Nat.mul_le_mul hz63 (by omega)
  have p2 : shortNewton divisor.val * (numerator.val % 2 ^ 64) ≤ 2 ^ 63 * (2 ^ 64 - 1) :=
    Nat.mul_le_mul hz63 (by omega)
  have p3 : shortNewton divisor.val * (numerator.val % 2 ^ 64) / 2 ^ 64 < 2 ^ 63 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
  unfold preparation.arith.normalized_quotient
  step with short_newton_triple divisor h1 as ⟨z, hz⟩
  simp only [lift]
  step as ⟨i1, hi1, _⟩
  have hi1v : i1.val = numerator.val / 2 ^ 64 := by rw [hi1, Nat.shiftRight_eq_div_pow]
  step as ⟨i2, hi2⟩
  all_goals try (simp only [core.convert.num.FromU128U64.from_val_eq, hz, hi1v, U128.max_eq]; omega)
  have hi2v : i2.val = shortNewton divisor.val * (numerator.val / 2 ^ 64) := by
    rw [hi2, hi1v]; simp only [core.convert.num.FromU128U64.from_val_eq, hz]
  step as ⟨i5, hi5⟩
  all_goals try (simp only [core.convert.num.FromU128U64.from_val_eq, u64_cast_val, hz, U128.max_eq]; omega)
  have hi5v : i5.val = shortNewton divisor.val * (numerator.val % 2 ^ 64) := by
    rw [hi5]; simp only [core.convert.num.FromU128U64.from_val_eq, u64_cast_val, hz]
  step as ⟨i6, hi6, _⟩
  have hi6v : i6.val = shortNewton divisor.val * (numerator.val % 2 ^ 64) / 2 ^ 64 := by
    rw [hi6, hi5v, Nat.shiftRight_eq_div_pow]
  step as ⟨t, ht⟩
  all_goals try (rw [hi2v, hi6v, U128.max_eq]; omega)
  step as ⟨i7, hi7, _⟩
  rw [u64_cast_val, hi7, ht, hi2v, hi6v, Nat.shiftRight_eq_div_pow]
  rfl

end FalconQ64.Refine
