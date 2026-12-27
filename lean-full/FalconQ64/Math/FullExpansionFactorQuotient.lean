/-
The local operator norm in Appendix D.2 is the supremum of a
quotient of Gram energies, taken over nonzero coefficient rows.
-/
import FalconQ64.Math.FullExpansionFactorGram

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Factor

open Matrix
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.StoredTreeGain

noncomputable section

section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def gram (a : UnitFactor I) (s : I → ℝ) (c : ℝ) :=
  a.U * Matrix.diagonal (fun i => (c / s i) ^ 2) * a.Uᵀ

def quadratic (M : Matrix I I ℝ) (x : I → ℝ) := (x ᵥ* M) ⬝ᵥ x

theorem quadratic_gram (a : UnitFactor I) (s x : I → ℝ) (c : ℝ) :
    quadratic (gram a s c) x = c ^ 2 * length s (x ᵥ* a.U) ^ 2 := by
  rw [quadratic, gram, ← vecMul_vecMul, dotProduct_vecMul_transpose, ← vecMul_vecMul,
    length_sq, Finset.mul_sum]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [vecMul_diagonal]
  simp only [div_eq_mul_inv]
  ring

def quotient (r : UnitFactor I) (l : UnitFactor J) (s : I → ℝ) (t : J → ℝ)
    (E : Matrix I J ℝ) (c : ℝ) (x : I → ℝ) :=
  quadratic (E * gram l t c * Eᵀ) x / quadratic (gram r s c) x

theorem quotient_eq (r : UnitFactor I) (l : UnitFactor J) (s : I → ℝ) (t : J → ℝ)
    (E : Matrix I J ℝ) {c : ℝ} (hc : 0 < c) (x : I → ℝ) :
    quotient r l s t E c x = (length t ((x ᵥ* E) ᵥ* l.U) / length s (x ᵥ* r.U)) ^ 2 := by
  have he : quadratic (E * gram l t c * Eᵀ) x = quadratic (gram l t c) (x ᵥ* E) := by
    rw [quadratic, ← vecMul_vecMul, dotProduct_vecMul_transpose, ← vecMul_vecMul, dotProduct_comm]
    rfl
  rw [quotient, he, quadratic_gram, quadratic_gram, mul_div_mul_left _ _ (pow_ne_zero _ hc.ne'), div_pow]

theorem quotient_lub {r : UnitFactor I} {l : UnitFactor J} {s : I → ℝ} {t : J → ℝ}
    {E : Matrix I J ℝ} {c w : ℝ} (i : I) (hc : 0 < c) (hs : ∀ j, 0 < s j)
    (hw : 0 ≤ w) (he : Gain s t (r.V * E * l.U) w) :
    IsLUB {y | ∃ x : I → ℝ, x ≠ 0 ∧ y = quotient r l s t E c x}
      (opNorm (rescale s t (r.V * E * l.U)) ^ 2) := by
  rw [rescale_norm _ _ _ hs]
  constructor
  · rintro y ⟨x, _, rfl⟩
    rw [quotient_eq _ _ _ _ _ hc]
    have h := he.lower hw (x ᵥ* r.U)
    rw [← vecMul_vecMul, ← vecMul_vecMul, vecMul_vecMul x r.U, r.right, vecMul_one] at h
    exact pow_le_pow_left₀ (div_nonneg (length_nonneg ..) (length_nonneg ..)) h 2
  · intro b hb
    have h (x : I → ℝ) (hx : x ≠ 0) :
        (length t ((x ᵥ* E) ᵥ* l.U) / length s (x ᵥ* r.U)) ^ 2 ≤ b := by
      rw [← quotient_eq _ _ _ _ _ hc]
      exact hb ⟨x, hx, rfl⟩
    have hb0 : 0 ≤ b := (sq_nonneg _).trans
      (h (fun _ => 1) (by intro e; exact one_ne_zero (congrFun e i)))
    have hg : Gain s t (r.V * E * l.U) (Real.sqrt b) := by
      apply local_gain
      intro x
      by_cases hx : x = 0
      · simp [hx]
      have hx' : x ᵥ* r.U ≠ 0 := by
        intro heq
        have ha := congrArg (fun v => v ᵥ* r.V) heq
        rw [vecMul_vecMul, r.right, vecMul_one, zero_vecMul] at ha
        exact hx ha
      exact (div_le_iff₀ (length_pos hs hx')).mp
        ((Real.le_sqrt (div_nonneg (length_nonneg ..) (length_nonneg ..)) hb0).mpr (h x hx))
    exact (Real.le_sqrt (he.nonneg hw) hb0).mp (hg.le (Real.sqrt_nonneg _))

end

variable {n L k d p : ℕ} {f g F G : Poly n}

theorem gram_fourier (hk : KeyCond n f g F G) (hn : n = 2 ^ (L + 1)) (b : Bool)
    (hkd : k + d = L) (hp : p < 2 ^ d) (x : Signal) :
    let r := tree (exactFamily f g F G) b k d p
    let s := scaled (scaleFactor n) (σ f g b k p)
    quadratic (gram r s (signingScale n)) (coefficients k x) =
      qm (subSpec f g b d p) (2 ^ (k + 1)) x := by
  have hu := signingScale_pos n
  have hs := sg_sigmaSig_pos n (by have := hk.deg; omega)
  dsimp only
  rw [quadratic_gram, length_scaled _ _ (scaleFactor_pos hk.deg), div_pow, gram_energy hk hn b hkd hp,
    show scaleFactor n = signingScale n / sigmaSig n by rfl]
  field_simp

end
end FalconQ64.Math.FullExpansion.Factor
