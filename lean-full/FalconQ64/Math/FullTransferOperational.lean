/-
Operational specialization of eq:attempt-composition. Hash-to-point
totality on supported salts removes the missing-target convention. The
source of the second comparison is strict evaluation of fresh bytes.
-/
import FalconQ64.Math.FullTransferTargets
import FalconQ64.Math.FullTransferRegular
import FalconQ64.Math.FullRetryHash

set_option autoImplicit false

namespace FalconQ64.Math.FullRegular

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.DirectSigner (directGamma AttemptCtx saltLen saltAtt)
open FalconQ64.Math.CandidateDist (degOf)
open FalconQ64.Math.FullGaussian (attV xHat)
open FalconQ64.Math.FullTransfer (Comparison beta_gt gamma_gt)
open FalconQ64.Math.FullLeaf (betaN delta)
open FalconQ64.Cert.FullQueryLoss (window)

variable {xof : Spec.Expand.Xof} {tabs : Spec.Expand.Tables} {Pw : ℕ → ℤ} {S : Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey}

/-- The complete adaptive attempt transcript retains rejections and
failures. The intermediate law is unchanged in the two comparisons. -/
theorem strict_comparisons (v : Variant)
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (req : List CandidateOutcome → Option AttemptCtx) (ht : TargetsDefined req)
    (pad : CandidateOutcome) (N r : ℕ) :
    let P := (transcriptDist req (saltAtt (Theorem5.attP S t f g F G)) pad N).map some
    let V := (transcriptDist req (saltAtt (attV S t)) pad N).map some
    let Q := (Theorem5.callStreams N (saltLen + bytes v t.n + r)).map
      (trace v S t req pad none N [])
    Comparison (directGamma (degOf n)) (N * xHat (degOf n)) V P ∧
    Comparison (betaN (degOf n)) ((N : ℝ) * (2 * n) * delta (degOf n)) Q V := by
  dsimp only
  rw [trace_strict_dist v hS req ht]
  exact ⟨(FullTransfer.transcript (gamma_gt _) (FullTransfer.xHat_nonneg _)
      (FullTransfer.attV_P hS) req pad N).map (gamma_gt _) some,
    (FullTransfer.transcript_Q_V (att_V v hS) req pad N).map (beta_gt _) some⟩

/-- Equation eq:attempt-composition in bits, directly for strict tapes.
The parameter N counts attempts. -/
theorem strict_composition (v : Variant)
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (req : List CandidateOutcome → Option AttemptCtx) (ht : TargetsDefined req)
    (pad : CandidateOutcome) (N r : ℕ) :
    let P := (transcriptDist req (saltAtt (Theorem5.attP S t f g F G)) pad N).map some
    let V := (transcriptDist req (saltAtt (attV S t)) pad N).map some
    let Q := (Theorem5.callStreams N (saltLen + bytes v t.n + r)).map
      (trace v S t req pad none N [])
    renyiBitPMF (directGamma (degOf n)) V P ≤ N * xHat (degOf n) / Real.log 2 ∧
    renyiBitPMF (betaN (degOf n)) Q V ≤
      (N : ℝ) * (2 * n) * delta (degOf n) / Real.log 2 := by
  have h := strict_comparisons v hS req ht pad N r
  exact ⟨h.1.bits, h.2.bits⟩

/-- Instantiation with the actual unbounded hash rule. There is no
statistical one-query assumption in these two divergence comparisons. -/
theorem unbounded_composition (v : Variant) (k : ForgeryBound.ReturnedKey n)
    (X : List ℕ → ℕ → ℕ) (M : List CandidateOutcome → List ℕ)
    (ht : ∀ hist, QueryHash.Terminates k X (M hist)) (N r : ℕ) :
    let req := some ∘ contexts k X M
    let P := (transcriptDist req
      (saltAtt (Theorem5.attP k.S k.t k.f k.g k.F k.G)) .retry N).map some
    let V := (transcriptDist req (saltAtt (attV k.S k.t)) .retry N).map some
    let Q := (Theorem5.callStreams N (saltLen + bytes v k.t.n + r)).map
      (trace v k.S k.t req .retry none N [])
    renyiBitPMF (directGamma (degOf n)) V P ≤ N * xHat (degOf n) / Real.log 2 ∧
    renyiBitPMF (betaN (degOf n)) Q V ≤
      (N : ℝ) * (2 * n) * delta (degOf n) / Real.log 2 :=
  strict_composition v k.setup _ (targetsDefined_contexts k X M ht) .retry N r

/-- The strict operational run succeeds in producing an entirely regular
attempt history except on a set of this probability. Individual outcomes
of the history can still be rejection or failure. -/
theorem regularExecution_window (v : Variant) (k : ForgeryBound.ReturnedKey n)
    (X : List ℕ → ℕ → ℕ) (M : List CandidateOutcome → List ℕ)
    (ht : ∀ hist, QueryHash.Terminates k X (M hist)) (r : ℕ) :
    prob (Theorem5.callStreams window (saltLen + bytes v k.t.n + r))
      {tps | ¬ regularExecution v k.S k.t (contexts k X M) window tps} ≤
        (2 : ℝ) ^ (-(1718 : ℝ)) := by
  let μ := Theorem5.callStreams window (saltLen + bytes v k.t.n + r)
  let req := contexts k X M
  let A := {tps | ¬ regularExecution v k.S k.t req window tps}
  have hr := irregularStreams_le_window v k.setup req r
    (fun hist => FullRetry.valid_context k X (M hist))
  have hA : prob μ A = prob μ (A ∩ μ.support) := by
    apply prob_congr_support
    intro x hx
    exact ⟨fun ha => ⟨ha, hx⟩, And.left⟩
  refine hA.trans_le ((TargetCoset.a6_prob_mono μ ?_).trans hr)
  intro tps hbad
  by_contra hg
  exact hbad.1 (regularExecution_of_supported v k.setup req (targetsDefined_contexts k X M ht)
    window r tps hbad.2 hg)

end FalconQ64.Math.FullRegular
