/-
Outward rounding of a quantity computed by directed dyadic arithmetic.
The checks refer to the analytical bounds, before rounding them to the
simpler constants used in the paper.
-/
import FalconQ64.Cert.Online

set_option autoImplicit false

namespace FalconQ64.Cert.BoxDisplay

open FalconQ64.Cert.Online (Box boxScale)

def lower (a : Box) (k : ℕ) : ℚ := 2^k * ((a.low : ℚ) / boxScale)
def upper (a : Box) (k : ℕ) : ℚ := 2^k * ((a.high : ℚ) / boxScale)

theorem scaled (a : Box) (k : ℕ) (h : a.valid = true) :
    (lower a k : ℝ) ≤ 2^k * a.val ∧ 2^k * a.val ≤ (upper a k : ℝ) := by
  have ha := a.encloses h
  unfold lower upper
  push_cast
  exact ⟨mul_le_mul_of_nonneg_left ha.1 (by positivity), mul_le_mul_of_nonneg_left ha.2 (by positivity)⟩

/-- Five decimal places after rescaling by `2^k`. -/
def decimal (a : Box) (k m : ℕ) : Bool :=
  a.valid && decide (((m:ℚ)-1) / 10^5 < lower a k) && decide (upper a k < (m:ℚ) / 10^5)

theorem decimal_sound {a : Box} {k m : ℕ} (h : decimal a k m = true) :
    ((m:ℝ)-1)/10^5 < 2^k * a.val ∧ 2^k * a.val < (m:ℝ)/10^5 := by
  simp only [decimal, Bool.and_eq_true, decide_eq_true_eq] at h
  have ha := scaled a k h.1.1
  have h₁ := (Rat.cast_lt (K := ℝ)).mpr h.1.2
  have h₂ := (Rat.cast_lt (K := ℝ)).mpr h.2
  push_cast at h₁ h₂
  exact ⟨h₁.trans_le ha.1, ha.2.trans_lt h₂⟩

end FalconQ64.Cert.BoxDisplay
