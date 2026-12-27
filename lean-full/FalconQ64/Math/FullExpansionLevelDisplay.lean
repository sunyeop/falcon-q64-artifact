/-
Numerical checks for the three evaluations of check_centers. The first
two supply the constant and linear contributions in Appendix D.6. The
last one supplies the reported values of T and U in Appendix D.7.
-/
import FalconQ64.Math.FullExpansionLevelMaximum
import FalconQ64.Math.ExpEnclosure
import FalconQ64.Cert.BoxDisplay

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level.Bounds.Display

open FalconQ64.Cert.Online (Box)
open FalconQ64.Cert.BoxDisplay (lower upper scaled decimal decimal_sound)
open FalconQ64.Spec.Walk (leafLevel)

noncomputable section

/-- A five-place upward rounding of a negative log to base two.
Here `k` shifts the exponent to the unit interval. -/
def logarithmic (a : Box) (k m : ℕ) : Bool :=
  let l : ℚ := k - ((m:ℚ)+1)/10^5
  let u : ℚ := k - (m:ℚ)/10^5
  a.valid && decide (0 ≤ l ∧ l ≤ 1) && decide (0 ≤ u ∧ u ≤ 1) &&
    decide (ExpEnclosure.high l < lower a k) && decide (upper a k < ExpEnclosure.low u)

def bits (m : ℕ) (x : ℝ) : Prop :=
  (2:ℝ)^(-(((m:ℝ)+1)/10^5)) < x ∧ x < (2:ℝ)^(-((m:ℝ)/10^5))

theorem logarithmic_sound {a : Box} {k m : ℕ} (h : logarithmic a k m = true) :
    bits m a.val := by
  simp only [logarithmic, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hv, hl⟩, hu⟩, h₁⟩, h₂⟩ := h
  have b := ExpEnclosure.scaled_interval k _ _ _ _ hl hu h₁ h₂ (scaled a k hv)
  push_cast at b
  rw [show (k:ℝ) - ((m:ℝ)+1)/10^5 - k = -(((m:ℝ)+1)/10^5) by ring,
      show (k:ℝ) - (m:ℝ)/10^5 - k = -((m:ℝ)/10^5) by ring] at b
  exact b

def bDigits (n : ℕ) : ℕ := if n = 512 then 8934958 else 8557705
def aDigits (n : ℕ) : ℕ := if n = 512 then 8149252 else 7704917
def tDigits (n : ℕ) : ℕ := if n = 512 then 33668273611 else 95179428675
def uDigits (n : ℕ) : ℕ := if n = 512 then 2407920182 else 5509902756

def affineCheck (n k : ℕ) : Bool :=
  logarithmic (bBox n k) (if n = 512 then 90 else 86) (bDigits n) &&
  logarithmic (aBox n k) (if n = 512 then 82 else 78) (aDigits n)

def rangeCheck (n k : ℕ) : Bool :=
  let E := maxE n
  decimal (T k Box.one E (input n k Box.one E) 0) 0 (tDigits n) &&
    decimal (U k Box.one E k) 0 (uDigits n)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem affine512 : affineCheck 512 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem affine1024 : affineCheck 1024 9 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem range512 : rangeCheck 512 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem range1024 : rangeCheck 1024 9 = true := by decide +kernel

/-- Tight bounds for the two affine evaluations before rounding the
majorant up to a common value for the degree. -/
theorem affine (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    bits (bDigits n) (intercept n (leafLevel n)) ∧ bits (aDigits n) (trace n (leafLevel n)) := by
  have h : affineCheck n (leafLevel n) = true := by
    rcases hn with rfl | rfl
    · rw [show leafLevel 512 = 8 by decide +kernel]
      exact affine512
    · rw [show leafLevel 1024 = 9 by decide +kernel]
      exact affine1024
  obtain ⟨hb, ha⟩ := Bool.and_eq_true_iff.mp h
  rw [← bBox_val, ← aBox_val]
  exact ⟨logarithmic_sound hb, logarithmic_sound ha⟩

def rounded (m : ℕ) (x : ℝ) : Prop :=
  ((m:ℝ)-1)/10^5 < x ∧ x < (m:ℝ)/10^5

/-- The left input includes the right correction. The output pass is
independent of the initial value of T. -/
theorem pair_max (n k : ℕ) (e : ℝ) (he : 0 ≤ e) :
    max (right n k 1 e 0).T (left n k 1 e e 0).T = inputs k 1 e (leftT n k 1 e) 0 ∧
      max (right n k 1 e k).U (left n k 1 e e k).U = outputs k 1 e k := by
  have h := pass_mono n k zero_le_one he (le_refl 0) le_rfl le_rfl
    (leftT_pos n k zero_le_one he)
  exact ⟨max_eq_right (h.T 0 (Nat.zero_le _)), max_self _⟩

/-- The two values printed at the common residual limit 15√n. -/
theorem ranges (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    let k := leafLevel n
    let e := 15 * Real.sqrt n
    rounded (tDigits n) (max (right n k 1 e 0).T (left n k 1 e e 0).T) ∧
      rounded (uDigits n) (max (right n k 1 e k).U (left n k 1 e e k).U) := by
  have h : rangeCheck n (leafLevel n) = true := by
    rcases hn with rfl | rfl
    · rw [show leafLevel 512 = 8 by decide +kernel]
      exact range512
    · rw [show leafLevel 1024 = 9 by decide +kernel]
      exact range1024
  obtain ⟨ht, hu⟩ := Bool.and_eq_true_iff.mp h
  have v := decimal_sound ht
  have w := decimal_sound hu
  simp only [pow_zero, one_mul, T_val, input_val, Box.one_val, maxE_val] at v
  simp only [pow_zero, one_mul, U_val, Box.one_val, maxE_val] at w
  intro k e
  have hp := pair_max n k e (by unfold e; positivity)
  rw [hp.1, hp.2]
  exact ⟨v, w⟩

end

end FalconQ64.Math.FullExpansion.Level.Bounds.Display
