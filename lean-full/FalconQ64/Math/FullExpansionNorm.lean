/-
Corollary 1 in b4413e1. The exact generator's two square-root tests imply
the integer bound on S and the real bound on T. The modular determinant
test used in Appendix A.7 recovers the exact identity on encoded keys.
-/
import FalconQ64.Math.KeyCondition
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion

open FalconQ64.Spec.KeyDomain

/-- Exact comparison performed by the generator in the Falcon specification. -/
def ExactNormTest {n : ℕ} (f g : Poly n) : Prop :=
  max (Real.sqrt (Smean n f g)) (Real.sqrt (Tmean n f g)) ≤
    117 / 100 * Real.sqrt (q : ℝ)

/-- Corollary 1, exact arithmetic. Integrality of the coefficient norm
is essential for rounding 16822.4121 down to 16822. -/
theorem exact_norms {n : ℕ} (hn : n = 512 ∨ n = 1024) {f g : Poly n}
    (h : ExactNormTest f g) :
    sqNorm f + sqNorm g ≤ (Sstar : ℤ) ∧ Tmean n f g < (Tstar : ℝ) := by
  have aux (t : ℝ) (ht : Real.sqrt t ≤ 117 / 100 * Real.sqrt (q : ℝ)) :
      t < (16823 : ℝ) := by
    have hp := pow_le_pow_left₀ (Real.sqrt_nonneg t) ht 2
    rw [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ q by positivity)] at hp
    norm_num [q] at hp
    by_cases hp' : 0 ≤ t
    · rw [Real.sq_sqrt hp'] at hp
      linarith
    · linarith
  obtain ⟨hs, ht⟩ := max_le_iff.mp h
  have hs' := aux _ hs
  rw [KeyCondition.Smean_eq hn] at hs'
  have hi : sqNorm f + sqNorm g < (16823 : ℤ) := by exact_mod_cast hs'
  refine ⟨?_, ?_⟩
  · unfold Sstar
    omega
  · simpa [Tstar] using aux _ ht

/-- Convert the exact norm tests to the key condition used in the expansion proof. -/
theorem keyCond_of_exact {n : ℕ} (hn : n = 512 ∨ n = 1024) {f g F G : Poly n}
    (hntru : negMul f G - negMul g F = qConst n)
    (hF : ∀ i, |F i| ≤ 127) (hG : ∀ i, |G i| ≤ 127)
    (h : ExactNormTest f g) : KeyCond n f g F G := by
  obtain ⟨hs, ht⟩ := exact_norms hn h
  exact ⟨hn, hntru, hF, hG, hs, ht.le⟩

/-- The determinant checked by Pornin's generator, before lifting to ℤ. -/
def GeneratorDetCheck {n : ℕ} (f g F G : Poly n) : Prop :=
  ∀ i, (negMul f G i - negMul g F i) % 2147473409 = qConst n i % 2147473409

/-- Appendix A.7. All coefficients are small enough for the check modulo
2147473409 to establish the exact negacyclic equation. -/
theorem generator_det_exact {n : ℕ} {raw : List ℕ} {f g F G : Poly n}
    (hE : Encoded n raw f g F)
    (hF : ∀ i, |F i| ≤ 127) (hG : ∀ i, |G i| ≤ 127)
    (h : GeneratorDetCheck f g F G) : negMul f G - negMul g F = qConst n := by
  have hn : n ≤ 1024 := by rcases hE.deg with h | h <;> omega
  have hfg (i : Fin n) : |f i| ≤ 128 ∧ |g i| ≤ 128 := by
    have h' := KeyCondition.encoded_fg_range hE i
    unfold secretBits at h'
    split_ifs at h' <;> rw [abs_le, abs_le] <;> omega
  funext i
  rw [Pi.sub_apply]
  have h₁ := KeyCondition.negMul_abs_le f G 128 127 (fun j => (hfg j).1) hG i
  have h₂ := KeyCondition.negMul_abs_le g F 128 127 (fun j => (hfg j).2) hF i
  have h₃ : 0 ≤ qConst n i ∧ qConst n i ≤ 12289 := by
    unfold qConst q
    split_ifs <;> norm_num
  have h₄ := h i
  rw [abs_le] at h₁ h₂
  omega

end FalconQ64.Math.FullExpansion
