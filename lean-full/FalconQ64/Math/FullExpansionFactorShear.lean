/-
The elementary block action isolated in the triangular factors
also gives the unrounded shear estimate for the level bounds.
-/
import FalconQ64.Math.FullExpansionFactorDiagonal

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Factor

open Matrix
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Spec.Walk (storedMult)
open FalconQ64.Math.StoredTreeGain (effW)

noncomputable section

def φ (c : ℝ) := (c + Real.sqrt (4 + c ^ 2)) / 2

theorem φ_pos {c : ℝ} (hc : 0 ≤ c) : 0 < φ c := by unfold φ; positivity

theorem φ_relation {c : ℝ} (hc : 0 ≤ c) : φ c - 1 / φ c = c := by
  have hp := φ_pos hc
  have h : φ c ^ 2 = 1 + c * φ c := by
    unfold φ
    have hh := Real.sq_sqrt (show 0 ≤ 4 + c ^ 2 by positivity)
    nlinarith only [hh]
  field_simp
  linarith only [h]

theorem shear_sq (a b : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    φ c ^ 2 * (a ^ 2 + b ^ 2) - a ^ 2 - (b + c * a) ^ 2 =
      c / φ c * (a - φ c * b) ^ 2 := by
  have hp := φ_pos hc
  have h := φ_relation hc
  have hh : φ c ^ 2 - 1 - c * φ c = 0 := by
    field_simp at h
    linarith only [h]
  field_simp
  linear_combination (a ^ 2 * (φ c + c) + b ^ 2 * φ c) * hh

theorem shear_le (a b : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    a ^ 2 + (b + c * a) ^ 2 ≤ φ c ^ 2 * (a ^ 2 + b ^ 2) := by
  have hp := φ_pos hc
  have h := shear_sq a b hc
  linarith only [h, mul_nonneg (div_nonneg hc hp.le) (sq_nonneg (a - φ c * b))]

section
variable {I J : Type} [Fintype I] [Fintype J] {s : I → ℝ} {t : J → ℝ}
  {A : Matrix I J ℝ} {c : ℝ}

theorem shear (hc : 0 ≤ c) (h : Gain s t A c) (x : I → ℝ) (y : J → ℝ) :
    length (Sum.elim s t) (Sum.elim x (y + x ᵥ* A)) ≤
      φ c * length (Sum.elim s t) (Sum.elim x y) ∧
    length (Sum.elim s t) (Sum.elim x (y - x ᵥ* A)) ≤
      φ c * length (Sum.elim s t) (Sum.elim x y) := by
  have h₁ (z : J → ℝ) (hz : length t z ≤ length t y + length t (x ᵥ* A)) :
      length (Sum.elim s t) (Sum.elim x z) ≤ φ c * length (Sum.elim s t) (Sum.elim x y) := by
    apply le_of_sq_le_sq _ (mul_nonneg (φ_pos hc).le (length_nonneg ..))
    rw [length_blocks, mul_pow, length_blocks]
    refine le_trans ?_ (shear_le _ _ hc)
    exact add_le_add le_rfl (pow_le_pow_left₀ (length_nonneg ..)
      (hz.trans (add_le_add le_rfl (h x))) 2)
  exact ⟨h₁ _ (length_add ..), h₁ _ (length_sub ..)⟩

end

variable {n L k d p : ℕ} {f g F G : Poly n} {S : Spec.Walk.Tables} {t : Spec.Storage.ExpandedKey}

theorem Estimate.shear (h : Estimate S t f g F G L) (b : Bool)
    (hkd : k + 1 + d = L) (hp : p < 2 ^ d) (x y : Row k) :
    let C := correction k (effW (storedMult S t) b k d p)
    let c := Node.maximum (n / 2 ^ d)
    let s := Sum.elim (unit k) (unit k)
    length s (Sum.elim x (y + x ᵥ* C)) ≤ φ c * length s (Sum.elim x y) ∧
    length s (Sum.elim x (y - x ᵥ* C)) ≤ φ c * length s (Sum.elim x y) := by
  have h₀ : 0 ≤ Node.maximum (n / 2 ^ d) := by unfold Node.maximum; positivity
  exact Factor.shear h₀ (h.local_product b hkd hp).1 x y

end
end FalconQ64.Math.FullExpansion.Factor
