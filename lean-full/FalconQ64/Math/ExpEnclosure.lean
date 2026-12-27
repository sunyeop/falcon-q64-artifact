/-
Rational bounds on the exponential near zero. The same degree and
remainder apply to the norm tail in Section 6.4 and to checking binary
exponents in Appendix F.3.
-/
import FalconQ64.Math.Ln2
import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false

namespace FalconQ64.Math.ExpEnclosure

def tr (x : ℚ) := ∑ j ∈ Finset.range 13, x^j / (j.factorial : ℚ)
def err (x : ℚ) := |x|^13 * (14 / ((13 : ℕ).factorial * (13 : ℚ)))

theorem enclosure (x : ℚ) (hx : |x| ≤ 1) :
    ((tr x - err x : ℚ) : ℝ) ≤ Real.exp (x : ℝ) ∧
      Real.exp (x : ℝ) ≤ ((tr x + err x : ℚ) : ℝ) := by
  have b := abs_le.mp (Real.exp_bound (by exact_mod_cast hx : |(x : ℝ)| ≤ 1)
    (by decide : 0 < 13))
  have poly : (tr x : ℝ) = ∑ j ∈ Finset.range 13, (x : ℝ)^j / (j.factorial : ℝ) := by simp [tr]
  have er : (err x : ℝ) = |(x : ℝ)|^13 *
      (((13 : ℕ).succ : ℝ) / (((13 : ℕ).factorial : ℝ) * ((13 : ℕ) : ℝ))) := by
    norm_num [err, Nat.factorial]
  rw [← poly, ← er] at b
  push_cast
  constructor <;> linarith only [b.1, b.2]

def logLo : ℚ := 69314718055 / 10^11
def logHi : ℚ := 69314718056 / 10^11

theorem log_bounds : (logLo : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (logHi : ℝ) :=
  ⟨((Rat.cast_le (K := ℝ)).2 (show logLo ≤ ln2Lo by decide +kernel)).trans log_two_enclosure.1,
    log_two_enclosure.2.trans ((Rat.cast_le (K := ℝ)).2 (show ln2Hi ≤ logHi by decide +kernel))⟩

def low (x : ℚ) := tr (logLo * x) - err (logLo * x)
def high (x : ℚ) := tr (logHi * x) + err (logHi * x)

/-- The integer part of the exponent can be handled by exact scaling.
Only the fractional part needs the series estimate. -/
theorem two_pow (x : ℚ) (hx : 0 ≤ x ∧ x ≤ 1) :
    (low x : ℝ) ≤ (2:ℝ)^(x:ℝ) ∧ (2:ℝ)^(x:ℝ) ≤ (high x : ℝ) := by
  have h (l : ℚ) (hl : 0 ≤ l ∧ l ≤ 1) : |l * x| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hl.1 hx.1)]
    exact (mul_le_mul hl.2 hx.2 hx.1 (by norm_num)).trans (by norm_num)
  have h₁ := (enclosure _ (h logLo (by decide +kernel))).1
  have h₂ := (enclosure _ (h logHi (by decide +kernel))).2
  have h₀ : (0 : ℝ) ≤ x := by exact_mod_cast hx.1
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [Rat.cast_mul] at h₁ h₂
  exact ⟨h₁.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right log_bounds.1 h₀)),
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right log_bounds.2 h₀)).trans h₂⟩

/-- A check on a rational enclosure of the scaled value suffices for
both ends of the printed binary exponent. -/
theorem scaled_interval {v : ℝ} (k : ℕ) (a b l u : ℚ)
    (h₁ : 0 ≤ a ∧ a ≤ 1) (h₂ : 0 ≤ b ∧ b ≤ 1)
    (lo : high a < l) (hi : u < low b)
    (hv : (l : ℝ) ≤ 2^k * v ∧ 2^k * v ≤ (u : ℝ)) :
    (2:ℝ)^((a:ℝ)-k) < v ∧ v < (2:ℝ)^((b:ℝ)-k) := by
  rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2),
    Real.rpow_sub (by norm_num : (0:ℝ) < 2), Real.rpow_natCast,
    div_lt_iff₀ (by positivity), lt_div_iff₀ (by positivity), mul_comm v]
  exact ⟨(two_pow _ h₁).2.trans_lt (((Rat.cast_lt (K := ℝ)).2 lo).trans_le hv.1),
    hv.2.trans_lt (((Rat.cast_lt (K := ℝ)).2 hi).trans_le (two_pow _ h₂).1)⟩

end FalconQ64.Math.ExpEnclosure
