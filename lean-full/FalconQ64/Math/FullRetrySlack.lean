/-
Rounding slack for the translated attempt. A change of probability at most
2^(-1783) covers exceptional coordinates before the counter test.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option exponentiation.threshold 2048

namespace FalconQ64.Math.FullRetry

theorem arithmetic_margin :
    (2 : ℝ)^(-(8691/10:ℝ)) + (2 : ℝ)^(-(1783:ℝ)) ≤ 1 / 2^869 := by
  have h : (2 : ℝ)^(-(1/10:ℝ)) ≤ 31/32 := by
    rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num)
      (by norm_num : (10 : ℕ) ≠ 0),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-(1/10:ℝ))), ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [show -(8691/10:ℝ) = -869 + -(1/10) by norm_num, Real.rpow_add (by norm_num)]
  refine (add_le_add (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (by norm_num) _))
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : -(1783 : ℝ) ≤ -874))).trans ?_
  norm_num

theorem irregular_le_first_margin : (2 : ℝ)^(-(1783:ℝ)) ≤ 1 / 2^33 := by
  rw [show (1:ℝ) / 2^33 = (2:ℝ)^(-(33:ℝ)) by norm_num]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

end FalconQ64.Math.FullRetry
