/-
Appendix C.3. Compare the six-term polynomial with the degree-eight
Taylor expansion of exp(-alpha*r) on the whole interval [0,1].
-/
import FalconQ64.Cert.FullWeightCoefficients
import FalconQ64.Math.FullWeightLaurent
import FalconQ64.Math.FullWeightTaylor

set_option autoImplicit false

namespace FalconQ64.Math.FullWeight

open FalconQ64.Cert.FullWeight

noncomputable def P (r : ℝ) : ℝ :=
  u * ∑ k ∈ Finset.range 6, (-1 : ℝ) ^ k * (psi k : ℝ) * r ^ k

noncomputable def T8 (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 9, (-(alpha * r)) ^ k / (k.factorial : ℝ)

theorem polynomial (r : ℝ) :
    P r = (18446744073709550324 - 399572145162490215 * r +
      4327536027821671 * r ^ 2 - 31246030782652 * r ^ 3 +
      169195038448 * r ^ 4 - 725120990 * r ^ 5) / 2 ^ 64 := by
  norm_num [P, u, Finset.sum_range_succ, psi]
  ring

/-- Every pair is nonnegative. The last two positive coefficients
together are bounded by the first negative coefficient. -/
theorem polynomial_unit (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ P r ∧ P r ≤ 1 := by
  let a : ℝ := 18446744073709550324 - 399572145162490215 * r
  let b : ℝ := 4327536027821671 - 31246030782652 * r
  let c : ℝ := 169195038448 - 725120990 * r
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hc : 0 ≤ c := by dsimp [c]; linarith
  have hrr : r ^ 2 ≤ r := by nlinarith
  have hp : P r = (a + r ^ 2 * (b + r ^ 2 * c)) / 2 ^ 64 := by
    rw [polynomial]; dsimp [a, b, c]; ring
  rw [hp]
  refine ⟨by positivity, ?_⟩
  have h2 : r ^ 2 * c ≤ c := mul_le_of_le_one_left hc (hrr.trans hr1)
  have h3 : b + r ^ 2 * c ≤ 399572145162490215 := by
    dsimp [b,c] at h2 ⊢
    linarith
  have h4 := mul_le_mul hrr h3 (by positivity) hr0
  rw [div_le_one (by positivity)]
  dsimp [a]
  linarith

/-- Coefficients of P - T8 before the substitution of the unit circle. -/
theorem subtract_taylor (r : ℝ) :
    P r - T8 r = ∑ k ∈ Finset.range 9, d k * r ^ k := by
  have hp : P r = u * ∑ k ∈ Finset.range 9, (-1 : ℝ) ^ k * (psi k : ℝ) * r ^ k := by
    norm_num [P, Finset.sum_range_succ, psi]
  rw [hp, Finset.mul_sum, T8, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show -(alpha * r) = (-1) * alpha * r by ring, mul_pow, mul_pow]
  unfold d
  ring

theorem alpha_range : 0 ≤ alpha ∧ alpha ≤ 1 := by
  unfold alpha
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- The Laurent coefficients cost <1293 units and the ninth-order
Taylor remainder costs <1 unit. -/
theorem polynomial_abs (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    |P r - Real.exp (-(alpha * r))| < 1294 * u := by
  obtain ⟨ha,ha'⟩ := alpha_range
  have hx : 0 ≤ alpha * r := mul_nonneg ha hr0
  have hx' : alpha * r ≤ alpha := mul_le_of_le_one_right ha hr1
  have hc : |P r - T8 r| < 1293 * u := by
    rw [subtract_taylor]
    exact lt_of_le_of_lt (laurent_bound d r hr0 hr1) coeff_sum
  have ht : |T8 r - Real.exp (-(alpha * r))| < u := by
    refine (taylor_bound _ hx (hx'.trans ha')).trans_lt ?_
    refine lt_of_le_of_lt ?_ taylor_small
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hx' 9) (by positivity)
  exact lt_of_le_of_lt (abs_sub_le (P r) (T8 r) _) (by linarith)

theorem polynomial_relative (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    |P r - Real.exp (-(alpha * r))| ≤ polyBudget * Real.exp (-(alpha * r)) := by
  have h : 0 ≤ alpha - alpha * r :=
    sub_nonneg.mpr (mul_le_of_le_one_right alpha_range.1 hr1)
  have h1 : 1 ≤ Real.exp alpha * Real.exp (-(alpha * r)) := by
    rw [← Real.exp_add, ← sub_eq_add_neg]
    exact Real.one_le_exp_iff.mpr h
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1294 * u by unfold u; positivity)
  have h3 : polyBudget = 1294 * u * Real.exp alpha := rfl
  rw [h3, mul_assoc]
  exact le_trans (polynomial_abs r hr0 hr1).le (by simpa only [mul_one] using h2)

end FalconQ64.Math.FullWeight
