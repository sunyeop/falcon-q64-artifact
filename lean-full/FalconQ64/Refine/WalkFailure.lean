/-
Consequences for the translated sampler at each fixed input. The intermediate
comparison uses the full integer Gaussian at the stored centers. The ideal
comparison then uses exact centers. The failure event is bounded before any
counter test or reconstruction, uniformly in the salt and hash challenge.
-/
import FalconQ64.Refine.WalkTotal
import FalconQ64.Refine.WalkComparison
import FalconQ64.Math.FullTransferTree

set_option autoImplicit false
set_option exponentiation.threshold 2048

namespace FalconQ64.Refine.WalkTotal

open Aeneas Aeneas.Std Result
open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.WalkSampler
open FalconQ64.Spec.DirectSigner (streamDelivers directCodeTables directGamma)
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Spec.PathDist (prob)
open FalconQ64.Spec.SignAttempt (candidateMap rangeFails)
open FalconQ64.Math
open FalconQ64.Math.CandidateDist (degOf distP)
open FalconQ64.Math.FullGaussian (distV)
open FalconQ64.Math.FullLeaf (betaN delta)
open FalconQ64.Math.GateEvents (signTargetOf)
open FalconQ64.Refine.WalkComparison (coordinateBound coordinateBound_le selectedPath selectedComparison)

variable {xof : Expand.Xof} {tabs : Expand.Tables} {P : ℕ → ℤ} {compact : Bool}
  {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ} {t : Storage.ExpandedKey}
  (hS : Math.SignerSetup xof tabs P directCodeTables compact raw f g F G h t)
  (I : Input t) (reader : List ℕ → shake.Shake256Reader)
  (hr : ∀ u ∈ (streamDist (directStreamLen t.n)).support, streamDelivers (reader u) u)

include hS in
/-- Per-feature Rényi bound for any reader coupling with the specified
uniform prefix. Shared mode keeps the sharper 7·2^(-81) per coordinate
obtained from the complete 128-draw block comparison. -/
theorem sample_pair_feature_bound {Ω : Type} (μ : PMF Ω) (source : Ω → shake.Shake256Reader)
    (u rest : Ω → List ℕ) (hu : μ.map u = streamDist (directStreamLen t.n))
    (hs : ∀ ω ∈ μ.support, streamDelivers (source ω) (u ω ++ rest ω)) :
    FullTransfer.Comparison (betaN (degOf n)) (2 * (n : ℝ) * coordinateBound (degOf n))
      (μ.map (fun ω => observe I (source ω)))
      ((distV directCodeTables t I.target).map (fun zs => some (pathView t I.target zs))) := by
  let k : Math.ForgeryBound.ReturnedKey n :=
    ⟨xof, tabs, P, directCodeTables, compact, raw, f, g, F, G, h, t, hS⟩
  rw [sample_pair_law_of_tapes hS I μ source u rest hu hs]
  exact (selectedPath k I.target).map (FullTransfer.beta_gt _)
    (fun zs => some (pathView t I.target zs))

include hS hr in
/-- The actual return flag and writes meet the full-paper Rényi bound.
The right-hand experiment uses the stored centers with Gaussian draws. -/
theorem sample_pair_comparison :
    FullTransfer.Comparison (betaN (degOf n)) (2 * (n : ℝ) * delta (degOf n))
      ((streamDist (directStreamLen t.n)).map (fun u => observe I (reader u)))
      ((distV directCodeTables t I.target).map (fun zs => some (pathView t I.target zs))) := by
  exact (sample_pair_feature_bound hS I _ reader id (fun _ => []) (PMF.map_id _)
    (fun u hu => by simpa using hr u hu)).mono
      (mul_le_mul_of_nonneg_left (coordinateBound_le _) (by positivity))

include hS hr in
/-- The full two-order event bound, with the ideal event probability
itself as input. This uses the common machine output map on all integer
paths, without discarding out-of-range histories. -/
theorem sample_pair_event_limit (E : Set (Option (Option Unit × List ℤ))) :
    prob ((streamDist (directStreamLen t.n)).map (fun u => observe I (reader u))) E ≤
      FullRetry.eventLimit n
        (prob ((distP f g F G I.target).map (fun zs => some (pathView t I.target zs))) E) :=
  FullRetry.eventLimit_of_comparisons n (sample_pair_comparison hS I reader hr)
    ((FullTransfer.candidate_V_P hS I.target).map (FullTransfer.gamma_gt _)
      (fun zs => some (pathView t I.target zs))) E le_rfl

include hS hr in
/-- An event transfer from the exact Gaussian on all integer paths to any
event observable on the translated return value and the written coordinates.
The intermediate exponent `a` separates the two orders. -/
theorem sample_pair_ideal_event (E : Set (Option (Option Unit × List ℤ))) {lam a b : ℝ}
    (hp : prob ((distP f g F G I.target).map (fun zs => some (pathView t I.target zs))) E ≤
      (2 : ℝ)^(-lam))
    (ha : a ≤ (lam - 1/1000) * (1 - 1/(directGamma (degOf n) : ℝ)))
    (hb : b ≤ (a - 1/1000) * (1 - 1/(betaN (degOf n) : ℝ))) :
    prob ((streamDist (directStreamLen t.n)).map (fun u => observe I (reader u))) E ≤
      (2 : ℝ)^(-b) := by
  exact (sample_pair_event_limit hS I reader hr E).trans
    (FullRetry.eventLimit_le n hS.key.deg (Math.prob_nonneg _ _) hp ha hb)

private theorem prob_maps_le {α β γ : Type} (μ : PMF α)
    (f : α → β) (g : α → γ) (A : Set β) (B : Set γ) (h : f ⁻¹' A ⊆ g ⁻¹' B) :
    prob (μ.map f) A ≤ prob (μ.map g) B := by
  simpa only [prob, PMF.toOuterMeasure_map_apply] using Math.TargetCoset.a6_prob_mono μ h

include hS in
private theorem projected_failure (salt : List ℕ) (c : Fin n → Fin 12289)
    (ht : I.target = (signTargetOf t salt c).tg) :
    prob (((distQd directCodeTables t I.target).map (fun zs => some (pathView t I.target zs))).map
      failed) {true} < 1 / 2^869 := by
  let k : Math.ForgeryBound.ReturnedKey n :=
    ⟨xof, tabs, P, directCodeTables, compact, raw, f, g, F, G, h, t, hS⟩
  rw [failed_path, ht]
  refine lt_of_le_of_lt ?_ (FullRetry.arithmetic_at_target_of_comparisons k _
    (selectedComparison k) (FullTransfer.candidate_V_P hS) salt c)
  unfold FullRetry.attempt
  refine prob_maps_le _ _ _ _ _ ?_
  intro zs hz
  change rangeFails ((walk (fxArith directCodeTables t) t.n (signTargetOf t salt c).tg
    (fun i => zs.getD i 0)).visits t.n) = true at hz
  change candidateMap directCodeTables t (signTargetOf t salt c) zs = .arithmeticFailure
  unfold candidateMap
  rw [ite_eq_left hz]
  rfl

include hS hr in
/-- At a genuine signing target, the translated sampler's range-failure
probability is below 2^(-869). The observer also counts any absent Aeneas
result as failure. No regularity hypothesis on the candidate is required. -/
theorem sample_pair_failure (salt : List ℕ) (c : Fin n → Fin 12289)
    (ht : I.target = (signTargetOf t salt c).tg) :
    prob (((streamDist (directStreamLen t.n)).map (fun u => observe I (reader u))).map failed)
      {true} < 1 / 2^869 := by
  rw [sample_pair_law hS I reader hr]
  exact projected_failure hS I salt c ht

include hS in
/-- The same strict bound as a direct event on the Rust function. It
covers any probability space realizing the uniform prefix, even if the
reader also delivers a correlated suffix. -/
theorem sample_pair_failure_raw {Ω : Type} (μ : PMF Ω) (source : Ω → shake.Shake256Reader)
    (u rest : Ω → List ℕ) (hu : μ.map u = streamDist (directStreamLen t.n))
    (hs : ∀ ω ∈ μ.support, streamDelivers (source ω) (u ω ++ rest ω))
    (salt : List ℕ) (c : Fin n → Fin 12289) (ht : I.target = (signTargetOf t salt c).tg) :
    prob μ {ω | ¬ ∃ z0' z1' buf' reader',
      signing.sample_pair I.key I.z0 I.z1 I.buffers (source ω) =
        ok (some (), z0', z1', buf', reader')} < 1 / 2^869 := by
  have hf : prob ((μ.map (fun ω => observe I (source ω))).map failed) {true} < 1 / 2^869 := by
    rw [sample_pair_law_of_tapes hS I μ source u rest hu hs]
    exact projected_failure hS I salt c ht
  have he : (fun ω => observe I (source ω)) ⁻¹' (failed ⁻¹' {true}) =
      {ω | ¬ ∃ z0' z1' buf' reader',
        signing.sample_pair I.key I.z0 I.z1 I.buffers (source ω) =
          ok (some (), z0', z1', buf', reader')} := by
    ext ω
    exact failed_iff I (source ω)
  rw [prob, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply, he] at hf
  exact hf

end FalconQ64.Refine.WalkTotal
