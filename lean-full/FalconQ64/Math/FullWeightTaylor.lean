/-
Appendix C.3 of the full manuscript.  The first omitted term bounds the error
of the degree-eight polynomial for exp (-x).  The two error budgets below
use the same formulas as check80.py and are compared with the printed
powers of two by exact rational inequalities.
-/
import FalconQ64.Cert.DirectWeight
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false

namespace FalconQ64.Math.FullWeight

open FalconQ64.Cert.ExpPoly

/-- On the entire unit interval the exponential series alternates with
nonincreasing absolute terms, so the first omitted term suffices. -/
theorem taylor_bound (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |(∑ k ∈ Finset.range 9, (-x)^k / (k.factorial : ℝ)) - Real.exp (-x)| ≤
      x^9 / (Nat.factorial 9 : ℝ) := by
  have hm : Antitone (fun k : ℕ => x ^ k / (k.factorial : ℝ)) := by
    refine antitone_nat_of_succ_le fun k => ?_
    apply div_le_div₀
    · positivity
    · rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) hx1
    · positivity
    · exact_mod_cast Nat.factorial_le (Nat.le_succ k)
  have h := alternating_series_error_bound _ hm (Real.summable_pow_div_factorial x) 9
  have hterm (k : ℕ) :
      (-1 : ℝ) ^ k * (x ^ k / k.factorial) = (-x) ^ k / k.factorial := by
    rw [← mul_div_assoc, ← mul_pow, neg_one_mul]
  simp only [hterm] at h
  rw [abs_sub_comm, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact h

/-- Relative error from the Laurent coefficients and Taylor remainder. -/
noncomputable def polyBudget : ℝ := 1294 * (1 / 2 ^ 64) * Real.exp (Real.log 2 / 32)

/-- Exponent error from the distance, the scaled square and two products. -/
noncomputable def exponentBudget : ℝ := 37 / 2 ^ 58 + 3 * (37 / 2) ^ 2 / 2 ^ 64 + 2 / 2 ^ 52

/-- Certify the printed polynomial budget by comparison in units of 2⁻⁶⁴. -/
theorem polyBudget_lt : polyBudget < (2 : ℝ)^(-(5358 : ℝ) / 100) := by
  have he : Real.exp (Real.log 2 / 32) ≤ 1 / (1 - 1 / 32) := by
    apply le_trans _ (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
    exact Real.exp_le_exp.mpr (by linarith only [Real.log_two_lt_d9])
  calc
    polyBudget ≤ 1294 * (1 / 2 ^ 64) * (1 / (1 - 1 / 32)) := by
      unfold polyBudget
      gcongr
    _ < 1370 / 2 ^ 64 := by norm_num
    _ ≤ _ := by
      have h := le_two_rpow_of_nat 1370 (2 ^ 64) 5358 (by decide) (by decide +kernel)
      norm_num at h ⊢
      exact h

/-- Upper enclosure of the printed polynomial error, for the looser
substitution made in the last line of the independent arithmetic check. -/
private theorem printed_poly_le :
    (2 : ℝ)^(-(5358 : ℝ) / 100) ≤ 10961 / 2 ^ 67 := by
  have hp := two_rpow_pow100 5358
  push_cast at hp
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (100 : ℕ) ≠ 0),
    hp, div_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast (show ((2 : ℕ) ^ 67) ^ 100 ≤ 10961 ^ 100 * 2 ^ 5358 by decide +kernel)

private theorem exponent_factor_le :
    (2 : ℝ)^exponentBudget ≤ 1 + 8032 / 2 ^ 64 := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  have hx : 0 ≤ exponentBudget := by unfold exponentBudget; positivity
  calc
    _ ≤ Real.exp (0.6931471808 * exponentBudget) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le hx)
    _ ≤ 1 / (1 - 0.6931471808 * exponentBudget) :=
        Real.exp_bound_div_one_sub_of_interval (by positivity) (by norm_num [exponentBudget])
    _ ≤ _ := by norm_num [exponentBudget]

/-- The final arithmetic check with the larger printed bound on the
polynomial error, as in check80.py. -/
theorem combined_printed_lt :
    ((1 + (2 : ℝ)^(-(5358 : ℝ) / 100))^32 + 600 * (1 / 2 ^ 64)) *
      (2 : ℝ)^exponentBudget - 1 < (2 : ℝ)^(-(4832 : ℝ) / 100) := by
  calc
    _ ≤ (((1 : ℝ) + 10961 / 2 ^ 67)^32 + 600 * (1 / 2 ^ 64)) *
        (1 + 8032 / 2 ^ 64) - 1 := by
      have hp := printed_poly_le
      have he := exponent_factor_le
      gcongr
    _ < 52498 / 2 ^ 64 := by norm_num
    _ ≤ _ := by
      have h := le_two_rpow_of_nat 52498 (2 ^ 64) 4832 (by decide) (by decide +kernel)
      norm_num at h ⊢
      exact h

/-- Combined relative error before the final floor in Appendix C.3. -/
theorem combined_lt :
    ((1 + polyBudget)^32 + 600 * (1 / 2 ^ 64)) * (2 : ℝ)^exponentBudget - 1 <
      (2 : ℝ)^(-(4832 : ℝ) / 100) := by
  refine lt_of_le_of_lt ?_ combined_printed_lt
  have h0 : 0 ≤ polyBudget := by unfold polyBudget; positivity
  have hp := polyBudget_lt.le
  gcongr

end FalconQ64.Math.FullWeight
