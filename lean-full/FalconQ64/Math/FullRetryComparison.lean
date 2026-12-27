/-
Full paper b4413e1, Appendix "Bounds for a single signing attempt".
The two distributions with Gaussian draws have support on integer paths of
length 2n. Every comparison below carries its own summability proof.
-/
import FalconQ64.Math.FullRetryBase
import FalconQ64.Math.FullRetryEvent
import FalconQ64.Math.FullVariation
import FalconQ64.Math.QueryArithmeticCore

set_option autoImplicit false
set_option exponentiation.threshold 2048

namespace FalconQ64.Math.FullRetry

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner
open FalconQ64.Spec.SignAttempt (SignTarget candidateMap)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Math.CandidateDist (degOf distP)
open FalconQ64.Math.GateEvents (epsTable signTargetOf signTargetOf_tg)
open FalconQ64.Math.FullTransfer (Comparison)
open FalconQ64.Math.FullGaussian (xHat distV)
open FalconQ64.Math.FullLeaf (betaN delta)

variable {n : ℕ}

/-- Sampler-specific comparison used by both variants. -/
def SamplerComparison (k : ForgeryBound.ReturnedKey n) (Q : Target → PMF (List ℤ)) : Prop :=
  ∀ tg, Comparison (betaN (degOf n) : ℝ) (2 * (n : ℝ) * delta (degOf n))
    (Q tg) (distV k.S k.t tg)

/-- Theorem 4 applied to the stored tree at all targets. -/
def TreeComparison (k : ForgeryBound.ReturnedKey n) : Prop :=
  ∀ tg, Comparison (directGamma (degOf n) : ℝ) (xHat (degOf n))
    (distV k.S k.t tg) (distP k.f k.g k.F k.G tg)

private theorem tv_sqrt {ι : Type} {P R : PMF ι} {α x y : ℝ}
    (h : Comparison α x P R) (ha : 2 ≤ α) (hy : 0 < y) (hx : x ≤ 2 * y)
    (hs : (α - 1) * (2 * y) ≤ 1 / 2) :
    tvPMF P R ≤ Real.sqrt y := by
  have hB : 2 * y ≤ 1 := by
    have h₁ : 1 ≤ α - 1 := by linarith
    linarith [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 2 * y by positivity)]
  simpa only [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] using
    FullVariation.tv_of_renyi P R α (2 * y) ha (by positivity) hB h.summable h.support
      (h.renyi.trans hx)

/-- The two square-root terms compare paths before the common output map.
The reconstruction term covers the change from machine to integer arithmetic. -/
theorem tv_at_target_of_comparisons (k : ForgeryBound.ReturnedKey n)
    (Q : Target → PMF (List ℤ)) (hQ : SamplerComparison k Q) (hT : TreeComparison k)
    (st : SignTarget) :
    tvPMF (attempt k Q st) (IntegerReference.attInt k.S k.t k.f k.g k.F k.G st) ≤ tvLimit n := by
  obtain ⟨hb, hd, hbs, _⟩ := sampler_limits n k.setup.key.deg
  obtain ⟨hg, hx, hgs, _⟩ := tree_limits (degOf n)
  have hB : tvPMF (Q st.tg) (distV k.S k.t st.tg) ≤ Real.sqrt (n * delta (degOf n)) := by
    exact tv_sqrt (hQ st.tg) hb hd (mul_assoc _ _ _).le hbs
  have hG : tvPMF (distV k.S k.t st.tg) (distP k.f k.g k.F k.G st.tg) ≤
      Real.sqrt (xHat (degOf n) / 2) := by
    exact tv_sqrt (hT st.tg) hg hx (by linarith) hgs
  have hpath := (QueryTV.tv_triangle (Q st.tg) (distV k.S k.t st.tg)
    (distP k.f k.g k.F k.G st.tg)).trans (add_le_add hB hG)
  unfold tvLimit
  refine (QueryTV.tv_triangle _ (Theorem5.attP k.S k.t k.f k.g k.F k.G st) _).trans
    (add_le_add ?_ (IntegerReference.attP_attInt_tv k.setup st))
  unfold attempt Theorem5.attP tvPMF
  rw [dens_map, dens_map]
  exact (tvDist_pushR_le _ _ _ (dens_isProb _) (dens_isProb _)).trans hpath

theorem event_of_tv {α : Type} {μ ν : PMF α} (E : Set α) {d : ℝ}
    (h : tvPMF μ ν ≤ d) : prob μ E ≤ prob ν E + d := by
  rw [prob_eq_massOn, prob_eq_massOn]
  exact (massOn_le_add_tvDist _ _ (dens_isProb μ) (dens_isProb ν) E).trans (add_le_add le_rfl h)

/-- Two probability-preservation steps. The intermediate exponent a avoids
rounding the two orders together. -/
theorem path_event_le (k : ForgeryBound.ReturnedKey n)
    (Q : Target → PMF (List ℤ)) (hQ : SamplerComparison k Q) (hT : TreeComparison k)
    (tg : Target) (E : Set (List ℤ)) {lam a b : ℝ}
    (hp : prob (distP k.f k.g k.F k.G tg) E ≤ (2:ℝ)^(-lam))
    (ha : a ≤ (lam - 1/1000) * (1 - 1/(directGamma (degOf n) : ℝ)))
    (hb : b ≤ (a - 1/1000) * (1 - 1/(betaN (degOf n) : ℝ))) :
    prob (Q tg) E ≤ (2:ℝ)^(-b) :=
  (eventLimit_of_comparisons n (hQ tg) (hT tg) E hp).trans
    (eventLimit_le n k.setup.key.deg (by positivity) le_rfl ha hb)

/-- The exact arithmetic-failure bound in the single-attempt appendix:
first couple the ideal output map to integer arithmetic, then apply
the two probability inequalities to its preimage on paths. -/
theorem arithmetic_formula (k : ForgeryBound.ReturnedKey n)
    (Q : Target → PMF (List ℤ)) (hQ : SamplerComparison k Q) (hT : TreeComparison k)
    (salt : List ℕ) (c : Fin n → Fin 12289) :
    prob (attempt k Q (signTargetOf k.t salt c)) {.arithmeticFailure} ≤
      eventLimit n (epsTable n) := by
  let st := signTargetOf k.t salt c
  let E := candidateMap k.S k.t st ⁻¹' {CandidateOutcome.arithmeticFailure}
  have h0 : prob (distP k.f k.g k.F k.G st.tg) E ≤ epsTable n := by
    have h := event_of_tv {CandidateOutcome.arithmeticFailure}
      (IntegerReference.attP_attInt_tv k.setup st)
    rw [QueryArithmetic.integer_no_failure k salt c, zero_add] at h
    simpa only [Theorem5.attP, prob, PMF.toOuterMeasure_map_apply] using h
  rw [attempt, prob, PMF.toOuterMeasure_map_apply]
  exact eventLimit_of_comparisons n (hQ st.tg) (hT st.tg) E h0

/-- Additional rounding margin for transfer to executable observations. -/
theorem arithmetic_with_margin (k : ForgeryBound.ReturnedKey n)
    (Q : Target → PMF (List ℤ)) (hQ : SamplerComparison k Q) (hT : TreeComparison k)
    (salt : List ℕ) (c : Fin n → Fin 12289) :
    prob (attempt k Q (signTargetOf k.t salt c)) {.arithmeticFailure} ≤
      (2 : ℝ)^(-(8691/10:ℝ)) :=
  (arithmetic_formula k Q hQ hT salt c).trans (arithmetic_limit n k.setup.key.deg)

theorem arithmetic_at_target_of_comparisons (k : ForgeryBound.ReturnedKey n)
    (Q : Target → PMF (List ℤ)) (hQ : SamplerComparison k Q) (hT : TreeComparison k)
    (salt : List ℕ) (c : Fin n → Fin 12289) :
    prob (attempt k Q (signTargetOf k.t salt c)) {.arithmeticFailure} < 1 / 2^869 :=
  (arithmetic_formula k Q hQ hT salt c).trans_lt (arithmetic_limit_lt n k.setup.key.deg)

/-- An exceptional coordinate is charged before the candidate output map.
This is the per-attempt quantity used by the translated-code coupling. -/
theorem irregular_at_target_of_comparisons (k : ForgeryBound.ReturnedKey n)
    (Q : Target → PMF (List ℤ)) (hQ : SamplerComparison k Q) (hT : TreeComparison k)
    (salt : List ℕ) (c : Fin n → Fin 12289) :
    prob (Q (signTargetOf k.t salt c).tg) {zs | ¬ NoReconException k.t.n zs} ≤
      (2 : ℝ) ^ (-(1783 : ℝ)) := by
  let tg := (signTargetOf k.t salt c).tg
  refine (eventLimit_of_comparisons n (hQ tg) (hT tg) _ ?_).trans
    (irregular_limit n k.setup.key.deg)
  unfold tg
  rw [signTargetOf_tg k.setup salt c, CandidateDist.tn_eq k.setup]
  simpa only [NoReconException, not_forall, not_and_or, not_lt] using
    IntegerReference.distP_irregular_le k.setup.key c

end FalconQ64.Math.FullRetry
