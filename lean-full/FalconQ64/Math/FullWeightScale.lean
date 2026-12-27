import FalconQ64.Cert.DirectWeight

/-!
Appendix C.3. Absolute errors of the two Q64 constants and of the
per-leaf factors Y and Y' in the scaled Gaussian density algorithm.
-/

set_option autoImplicit false

namespace FalconQ64.Math.FullWeight

open FalconQ64.Spec.DirectGroup

/-- K₁ is within half a Q64 unit of the reciprocal of twice log 2.
Both rational endpoint tests use the certified series enclosure for log 2. -/
theorem k1_round :
    |(squareConst : ℝ) / 2 ^ 64 - 1 / (2 * Real.log 2)| < (1 / 2 ^ 64) / 2 := by
  have hlo : (1 : ℚ) < ((squareConst : ℚ) / 2 ^ 64 + (1 / 2 ^ 64) / 2) *
      (2 * ln2Lo) := by decide +kernel
  have hhi : ((squareConst : ℚ) / 2 ^ 64 - (1 / 2 ^ 64) / 2) *
      (2 * ln2Hi) < 1 := by decide +kernel
  have lo := (Rat.cast_lt (K := ℝ)).mpr hlo
  have hi := (Rat.cast_lt (K := ℝ)).mpr hhi
  push_cast at lo hi
  obtain ⟨hL, hU⟩ := log_two_enclosure
  have hlog : 0 < 2 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  rw [abs_lt]
  constructor
  · have h : 1 / (2 * Real.log 2) < (squareConst : ℝ) / 2 ^ 64 + (1 / 2 ^ 64) / 2 := by
      rw [div_lt_iff₀ hlog]
      exact lo.trans_le (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hL (by norm_num)) (by positivity))
    linarith only [h]
  · have h : (squareConst : ℝ) / 2 ^ 64 - (1 / 2 ^ 64) / 2 < 1 / (2 * Real.log 2) := by
      rw [lt_div_iff₀ hlog]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hU (by norm_num)) (by norm_num [squareConst])) hi
    linarith only [h]

/-- The certified one-sided bounds obtained by squaring against the π
enclosure imply the half-unit bound for K₂ since √(2π) > 2. -/
theorem k2_round :
    |(scaleConst : ℝ) / 2 ^ 64 - 1 / Real.sqrt (2 * Real.pi)| < (1 / 2 ^ 64) / 2 := by
  have hs : (2 : ℝ) < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [Real.pi_gt_three]
  have h : (1 / 2 ^ 64) / Real.sqrt (2 * Real.pi) < (1 / 2 ^ 64) / 2 :=
    div_lt_div_of_pos_left (by positivity) (by norm_num) hs
  obtain ⟨hl, hu⟩ := Cert.DirectWeight.scaleConst_close
  rw [sub_div] at hl
  rw [scaleConst, abs_lt]
  push_cast
  constructor <;> linarith only [h, hl, hu]

/-- The discarded low word costs strictly less than one Q64 unit. -/
private theorem hp_error_q64 (a b : ℕ) :
    |(highProduct a b : ℝ) / 2 ^ 64 - (a : ℝ) / 2 ^ 64 * ((b : ℝ) / 2 ^ 64)| <
      1 / 2 ^ 64 := by
  have h : 2 ^ 64 * (highProduct a b : ℝ) + ((a * b % 2 ^ 64 : ℕ) : ℝ) = (a : ℝ) * b := by
    rw [highProduct]
    exact_mod_cast Nat.div_add_mod (a * b) (2 ^ 64)
  have hlo : (0 : ℝ) ≤ ((a * b % 2 ^ 64 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hhi : ((a * b % 2 ^ 64 : ℕ) : ℝ) < 2 ^ 64 := by
    exact_mod_cast Nat.mod_lt _ (by positivity)
  rw [abs_lt]
  constructor <;> linarith only [h, hlo, hhi]

private theorem word_unit (a : ℕ) (ha : a < 2 ^ 64) :
    |(a : ℝ) / 2 ^ 64| ≤ 1 := by
  rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
  exact_mod_cast ha.le

/-- An input error e, half a unit from the constant and one unit from hp.
The two multipliers of errors, K · 2⁻⁶⁴ and the exact input, are bounded by one. -/
private theorem hp_constant (a K : ℕ) (x y e : ℝ) (hx : |x| ≤ 1) (hK : K < 2 ^ 64)
    (ha : |(a : ℝ) / 2 ^ 64 - x| ≤ e)
    (hk : |(K : ℝ) / 2 ^ 64 - y| < (1 / 2 ^ 64) / 2) :
    |(highProduct a K : ℝ) / 2 ^ 64 - x * y| < 1 / 2 ^ 64 + (e + (1 / 2 ^ 64) / 2) := by
  let A := (a : ℝ) / 2 ^ 64
  let k := (K : ℝ) / 2 ^ 64
  have h₁ : |(A - x) * k| ≤ e := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (word_unit K hK)).trans ha
  have h₂ : |x * (k - y)| < (1 / 2 ^ 64) / 2 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hx) hk
  calc
    _ ≤ |(highProduct a K : ℝ) / 2 ^ 64 - A * k| + |A * k - x * y| := abs_sub_le _ _ _
    _ < _ := by
      refine add_lt_add (hp_error_q64 a K) ?_
      rw [show A * k - x * y = (A - x) * k + x * (k - y) by ring]
      exact lt_of_le_of_lt (abs_add_le _ _) (add_lt_add_of_le_of_lt h₁ h₂)

/-- Y = hp(hp(V,V),K₁). The two floors and the rounded constant
cost less than 5/2 units in total, hence less than the stated 3 units. -/
theorem square_error (w : ℕ) (hw : w < 2 ^ 64) :
    |(scaledSquareOf w : ℝ) / 2 ^ 64 - ((w : ℝ) / 2 ^ 64) ^ 2 / (2 * Real.log 2)| <
      3 / 2 ^ 64 := by
  have hx : |((w : ℝ) / 2 ^ 64) ^ 2| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (word_unit w hw)
  have ha := hp_error_q64 w w
  rw [← sq] at ha
  have h := hp_constant (highProduct w w) squareConst _ _ _ hx
    (by norm_num [squareConst]) ha.le k1_round
  rw [← mul_div_assoc, mul_one] at h
  exact h.trans (by norm_num)

/-- Y' = hp(V,K₂). Only the final floor and the rounded constant contribute. -/
theorem scale_error (w : ℕ) (hw : w < 2 ^ 64) :
    |(scaleOf w : ℝ) / 2 ^ 64 - (w : ℝ) / 2 ^ 64 / Real.sqrt (2 * Real.pi)| <
      (3 / 2) / 2 ^ 64 := by
  have ha : |(w : ℝ) / 2 ^ 64 - (w : ℝ) / 2 ^ 64| ≤ 0 := by rw [sub_self, abs_zero]
  have h := hp_constant w scaleConst _ _ _ (word_unit w hw)
    (by norm_num [scaleConst]) ha k2_round
  rw [← mul_div_assoc, mul_one] at h
  exact lt_of_lt_of_eq h (by ring)

end FalconQ64.Math.FullWeight
