/-
Comparison with CenterError. The new displacement coefficient is
strictly smaller than the one in the existing numerical circuit.
Both upper bounds are for exactly the same standardized residuals.
-/
import FalconQ64.Math.FullExpansionFactorFrequency

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Factor

open FalconQ64.Spec.Walk
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.CenterError (centerDisp aTable bTable)
open FalconQ64.Math.IdealGeometry (idealCenters)
open FalconQ64.Cert.Online (certParams)

noncomputable section

variable {n L : ℕ} {f g F G : Poly n} {S : Tables} {t : Spec.Storage.ExpandedKey}

theorem ξ_lt_k (hd : n = 512 ∨ n = 1024) : ξ n < (certParams n).toParams.k := by
  let J := (certParams n).toParams.J
  have h : ξ n ^ 2 < J ∧ J < 1 := by
    rcases hd with rfl | rfl <;>
      norm_num [J, ξ, κ, ratio, Root.P, Spectrum.u, Cert.Online.Params.J, certParams,
        Cert.Online.RatParams.toParams, Cert.Online.fr]
  have h₁ : Real.sqrt J < 1 := by rw [Real.sqrt_lt' (by norm_num), one_pow]; exact h.2
  have h₂ : ξ n < Real.sqrt J := (Real.lt_sqrt (ξ_nonneg n)).mpr h.1
  change ξ n < Real.sqrt J / (1 - Real.sqrt J)
  rw [lt_div_iff₀ (sub_pos.mpr h₁)]
  exact (mul_le_of_le_one_right (ξ_nonneg _) (sub_le_self _ (Real.sqrt_nonneg _))).trans_lt h₂

/-- The exact old displacement interface with the new matrix proof.
No legacy bound on the squared multiplier defect is needed here. -/
theorem Estimate.compatible (h : Estimate S t f g F G L) (hd : n = 512 ∨ n = 1024)
    (tg : Target) (z : History) :
    Real.sqrt (∑ i ∈ Finset.range (2 * n),
      ((cStored S t tg z).getD i 0 - (idealCenters f g F G tg z).getD i 0) ^ 2 / storedSigma t i ^ 2) ≤
    (certParams n).toParams.k * Real.sqrt (∑ i ∈ Finset.range (2 * n),
      ((z i : ℝ) - (cStored S t tg z).getD i 0) ^ 2 / storedSigma t i ^ 2) :=
  (h.stored_ideal_close tg z).trans (mul_le_mul_of_nonneg_right (ξ_lt_k hd).le (Real.sqrt_nonneg _))

def rounding (S : Tables) (t : Spec.Storage.ExpandedKey) (n : ℕ) (tg : Target) (z : History) :=
  Real.sqrt (∑ i ∈ Finset.range (2 * n),
    (fixed S t tg z i - (cStored S t tg z).getD i 0) ^ 2 / storedSigma t i ^ 2)

def bound (S : Tables) (t : Spec.Storage.ExpandedKey) (n : ℕ) (tg : Target) (z : History) :=
  ξ n * Real.sqrt (∑ i ∈ Finset.range (2 * n), stdResidual S t tg z i ^ 2) +
    (1 + ξ n) * rounding S t n tg z

theorem Estimate.centerDisp_le (h : Estimate S t f g F G L) (tg : Target) (z : History) :
    centerDisp S t (Math.Walk.idealTreeOf f g F G) n tg z ≤ Factor.bound S t n tg z ^ 2 := by
  have h₀ : 0 ≤ centerDisp S t (Math.Walk.idealTreeOf f g F G) n tg z :=
    Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  exact (Real.sq_sqrt h₀).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (h.fixed_ideal_close tg z) 2)

/-- The same target-independent intercept and nonnegative coefficients
as Theorem 3, with the additional matrix bound on each history. -/
def Combined (S : Tables) (t : Spec.Storage.ExpandedKey) (f g F G : Poly n) : Prop :=
  ∃ (b : ℝ) (a : ℕ → ℝ), 0 ≤ b ∧ (∀ i, 0 ≤ a i) ∧ b ≤ bTable n ∧
    ∑ i ∈ Finset.range (2 * n), a i ≤ aTable n ∧
    ∀ (tg : Target) (z : History), centerDisp S t (Math.Walk.idealTreeOf f g F G) n tg z ≤
      min (bound S t n tg z ^ 2)
        (b + ∑ i ∈ Finset.range (2 * n), a i * stdResidual S t tg z i ^ 2)

theorem Estimate.combine (h : Estimate S t f g F G L) (hc : CenterEstimate S t f g F G) :
    Combined S t f g F G := by
  obtain ⟨b, a, hb, ha, hB, hA, hw⟩ := hc
  exact ⟨b, a, hb, ha, hB, hA, fun tg z => le_min (h.centerDisp_le tg z) (hw tg z)⟩

theorem Combined.centers (h : Combined S t f g F G) : CenterEstimate S t f g F G := by
  obtain ⟨b, a, hb, ha, hB, hA, hw⟩ := h
  exact ⟨b, a, hb, ha, hB, hA, fun tg z => (hw tg z).trans (min_le_right _ _)⟩

end
end FalconQ64.Math.FullExpansion.Factor
