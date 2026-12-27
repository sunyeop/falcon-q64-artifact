/-
Changing from the exact leaf widths to the rounded signing scale
and then to the stored inverse widths, for arbitrary matrix sizes.
-/
import FalconQ64.Math.FullExpansionFactorMaximum

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Factor

open Matrix
open FalconQ64.Spec.Tree (treeDegree isigmaScale)

noncomputable section

def scaleFactor (n : ℕ) := (2 : ℝ) ^ 64 / (isigmaScale (treeDegree n) : ℝ) / sigmaSig n

def ratio : ℝ := 1 + 1 / 2 ^ 49

def ξ (n : ℕ) := ratio ^ 2 * κ n

theorem ratio_pos : 0 < ratio := by norm_num [ratio]

theorem ξ_nonneg (n : ℕ) : 0 ≤ ξ n := mul_nonneg (sq_nonneg _) (κ_nonneg n)

theorem scaleFactor_pos {n : ℕ} (hd : n = 512 ∨ n = 1024) : 0 < scaleFactor n := by
  have h : |scaleFactor n - 1| < 48 * uT := Precision.scale hd
  obtain ⟨hl, _⟩ := abs_lt.mp h
  unfold uT at hl
  linarith

def Near (s t : ℝ) : Prop :=
  0 < s ∧ 0 < t ∧ s ≤ ratio * t ∧ t ≤ ratio * s

/-- Appendix A.5 evaluated at the uniform error of the last diagonal.
The signing scale is already rounded on both sides of this comparison. -/
def eV (n : ℕ) := isigmaErr n (Precision.etaStar n)

def rhoW (n : ℕ) := 1 / (1 - eV n) - 1

theorem one_add_rhoW (n : ℕ) : 1 + rhoW n = 1 / (1 - eV n) := by
  unfold rhoW
  ring

theorem eV_lt {n : ℕ} (hd : n = 512 ∨ n = 1024) : eV n < 1 := by
  obtain ⟨h0, h1, _⟩ := Precision.eta_bounds hd
  exact (Precision.inverse_width hd (h0.trans h1) le_rfl).trans (by norm_num [uT])

theorem rhoW_lt {n : ℕ} (hd : n = 512 ∨ n = 1024) : rhoW n < 1 / 2 ^ 49 := by
  unfold rhoW
  linarith only [show 1 / (1 - eV n) < 1 + 1 / 2 ^ 49 from Precision.reciprocal_factor hd]

/-- The two ratios from D.2, before the numerical relaxation in D.3. -/
def WidthRatios (n : ℕ) (s t : ℝ) : Prop :=
  s / t ≤ 1 + rhoW n ∧ t / s ≤ 1 + rhoW n

/-- A relative error of the inverse word gives both comparisons of
the corresponding standard deviations. In the first direction use
(1-e_V)(1+e_V) ≤ 1. -/
theorem width_ratios_of_word {n : ℕ} (hd : n = 512 ∨ n = 1024)
    {T V : ℝ} (ht : 0 < T) (hw : |V - T| ≤ eV n * T) :
    WidthRatios n (2 ^ 64 / T) (2 ^ 64 / V) := by
  have hp : 0 < 1 - eV n := sub_pos.mpr (eV_lt hd)
  obtain ⟨lo,hi⟩ := abs_le.mp hw
  have hv₀ : T * (1 - eV n) ≤ V := by linarith only [lo]
  have hv : 0 < V := (mul_pos ht hp).trans_le hv₀
  have hv₁ : V * (1 - eV n) ≤ T := by
    have hu : V ≤ T * (1 + eV n) := by linarith only [hi]
    refine (mul_le_mul_of_nonneg_right hu hp.le).trans ?_
    linarith only [mul_nonneg ht.le (sq_nonneg (eV n))]
  unfold WidthRatios
  rw [one_add_rhoW, show 2 ^ 64 / T / (2 ^ 64 / V) = V / T by field_simp,
    show 2 ^ 64 / V / (2 ^ 64 / T) = T / V by field_simp,
    div_le_div_iff₀ ht hp, div_le_div_iff₀ hv hp, one_mul, one_mul]
  exact ⟨hv₁, hv₀⟩

theorem WidthRatios.near {n : ℕ} (hd : n = 512 ∨ n = 1024) {s t : ℝ}
    (h : WidthRatios n s t) (hs : 0 < s) (ht : 0 < t) : Near s t := by
  have hw : 1 + rhoW n ≤ ratio := add_le_add le_rfl (rhoW_lt hd).le
  exact ⟨hs, ht, (div_le_iff₀ ht).mp (h.1.trans hw), (div_le_iff₀ hs).mp (h.2.trans hw)⟩

theorem rounded_near {n : ℕ} (hd : n = 512 ∨ n = 1024) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (h : |t / s - 1| < 1086 * uT) : Near (scaleFactor n * s) t := by
  have h' : |scaleFactor n - 1| < 48 * uT := Precision.scale hd
  obtain ⟨hl, hr⟩ := abs_lt.mp h
  obtain ⟨hl', hr'⟩ := abs_lt.mp h'
  unfold uT at hl hr hl' hr'
  have h₁ : scaleFactor n ≤ ratio * (t / s) := by unfold ratio; linarith only [hr', hl]
  have h₂ : t / s ≤ ratio * scaleFactor n := by unfold ratio; linarith only [hl', hr]
  rw [← mul_div_assoc] at h₁
  exact ⟨mul_pos (scaleFactor_pos hd) hs, ht, (le_div_iff₀ hs).mp h₁,
    (div_le_iff₀ hs).mp h₂ |>.trans_eq (mul_assoc ..)⟩

section
variable {I J : Type} [Fintype I] [Fintype J] {s t : I → ℝ} {a : ℝ}

def scaled (a : ℝ) (s : I → ℝ) := fun i => a * s i

theorem length_scaled (s x : I → ℝ) (ha : 0 < a) :
    length (scaled a s) x = length s x / a := by
  apply (sq_eq_sq₀ (length_nonneg ..) (div_nonneg (length_nonneg ..) ha.le)).mp
  rw [div_pow, length_sq, length_sq, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [scaled, mul_comm a, ← div_div, div_pow]

theorem length_le (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (h : ∀ i, s i ≤ ratio * t i) (x : I → ℝ) :
    length t x ≤ ratio * length s x := by
  apply le_of_sq_le_sq _ (mul_nonneg ratio_pos.le (length_nonneg ..))
  rw [length_sq, mul_pow, length_sq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow, ← sq_abs (x i / t i), ← sq_abs (ratio * _), abs_div, abs_mul,
    abs_of_pos ratio_pos, abs_div, abs_of_pos (ht i), abs_of_pos (hs i), ← mul_div_assoc]
  apply pow_le_pow_left₀ (by have := ht i; positivity)
  rw [div_le_div_iff₀ (ht i) (hs i), mul_assoc, mul_left_comm ratio]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

variable [DecidableEq I] [DecidableEq J]

/-- Conjugation is unchanged by the common rounded scale. -/
theorem rescale_scaled (s : I → ℝ) (t : J → ℝ) (A : Matrix I J ℝ) (ha : 0 < a) :
    rescale (scaled a s) (scaled a t) A = rescale s t A := by
  ext i j
  simp only [rescale, Matrix.mul_diagonal, Matrix.diagonal_mul, scaled, _root_.mul_inv_rev]
  field_simp

omit [DecidableEq I] in
theorem Gain.scaled {A : Matrix I I ℝ} {c : ℝ} (h : Gain s s A c) (ha : 0 < a) :
    Gain (Factor.scaled a s) (Factor.scaled a s) A c := by
  intro x
  rw [length_scaled _ _ ha, length_scaled _ _ ha, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h x) ha.le

theorem Gain.stored {n : ℕ} {A : Matrix I I ℝ} (h : Gain s s A (κ n))
    (hd : n = 512 ∨ n = 1024) (hc : ∀ i, Near (scaleFactor n * s i) (t i)) : Tight t A (ξ n) := by
  have hs : ∀ i, 0 < Factor.scaled (scaleFactor n) s i := fun i => (hc i).1
  have ht := fun i => (hc i).2.1
  have h₁ := length_le hs ht (fun i => (hc i).2.2.1)
  have h₂ := length_le ht hs (fun i => (hc i).2.2.2)
  refine Gain.tight ?_ ht (ξ_nonneg _)
  intro x
  calc
    _ ≤ _ := h₁ (x ᵥ* A)
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.scaled (scaleFactor_pos hd) x) ratio_pos.le
    _ ≤ Factor.ratio * (κ n * (Factor.ratio * length t x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h₂ x) (κ_nonneg n)) ratio_pos.le
    _ = ξ n * length t x := by rw [ξ]; ring

end
end
end FalconQ64.Math.FullExpansion.Factor
