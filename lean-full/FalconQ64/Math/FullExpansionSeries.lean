/-
Appendix A.7. Accumulation of each local error after division by the
gain of the exact forward transform. Both arithmetic models use the
same geometric sum, with different roundoff constants.
-/
import FalconQ64.Math.FullExpansionButterfly

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.FFTSeries
noncomputable section

/-- The first term is 1/√2. Each subsequent term is smaller by that factor. -/
def discounts (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, 1 / Real.sqrt (2 ^ (i + 1))

theorem discounts_nonneg (k : ℕ) : 0 ≤ discounts k :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- Keep the unused part of the geometric majorant at every finite prefix. -/
theorem discounts_lt (k : ℕ) : discounts k < 5 / 2 := by
  suffices h : discounts k + (5 / 2) / Real.sqrt (2 ^ k) ≤ 5 / 2 from
    lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) h
  induction k with
  | zero => norm_num [discounts]
  | succ i ih =>
    have h : (7 : ℝ) / 5 ≤ Real.sqrt 2 :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have he : 1 / Real.sqrt (2 ^ (i + 1)) + (5/2) / Real.sqrt (2 ^ (i + 1)) ≤
        (5 / 2) / Real.sqrt (2 ^ i) := by
      rw [← add_div, pow_succ, Real.sqrt_mul (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg ((2 : ℝ) ^ i))]
    rw [show discounts (i+1) = discounts i + 1 / Real.sqrt (2 ^ (i+1)) from
      Finset.sum_range_succ _ _, add_assoc]
    exact (add_le_add_right he _).trans ih

/-- Exact normalized error bound with roundoff at every stage. Here a
bounds the initial norm, d the relative error, and c the absolute error
in a stage. The permitted errors are nonnegative. -/
theorem forward {k : ℕ} {a d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    (e : ℕ → ℝ) (h0 : e 0 = 0)
    (step : ∀ i < k, e (i+1) ≤ c + Real.sqrt 2 * d * (e i + Real.sqrt (2 ^ i) * a) +
      Real.sqrt 2 * e i) :
    e k / Real.sqrt (2 ^ k) ≤ a * ((1+d)^k - 1) + c * (1+d)^k * discounts k := by
  induction k with
  | zero => simp [h0, discounts]
  | succ i ih =>
    have h := ih (fun j hj => step j (by omega))
    have h₁ : e (i+1) / Real.sqrt (2 ^ (i+1)) ≤
        (1+d) * (e i / Real.sqrt (2 ^ i)) + a*d + c * (1 / Real.sqrt (2 ^ (i+1))) := by
      rw [div_le_iff₀ (by positivity)]
      refine (step i (by omega)).trans_eq ?_
      rw [pow_succ, Real.sqrt_mul (by positivity)]
      field_simp
      ring
    have h₂ := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + d by positivity)
    have h₃ := mul_le_mul_of_nonneg_right
      (one_le_pow₀ (show 1 ≤ 1 + d by linarith) (n := i+1))
      (show 0 ≤ c * (1 / Real.sqrt (2 ^ (i+1))) by positivity)
    rw [show discounts (i+1) = discounts i + 1 / Real.sqrt (2 ^ (i+1)) from
      Finset.sum_range_succ _ _]
    rw [pow_succ (1+d)] at h₃ ⊢
    linarith only [h₁, h₂, h₃]

end
end FalconQ64.Math.FullExpansion.FFTSeries
