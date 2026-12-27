/-
The actual deterministic sampler and traversal evaluated on fresh bytes.
Every comparison is stated directly on this pushforward, with the same
unbounded Gaussian intermediate law for both feature profiles.
-/
import FalconQ64.Math.FullTransferTape
import FalconQ64.Math.FullTransfer

set_option autoImplicit false

namespace FalconQ64.Math.FullRegular

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.SignAttempt (SignTarget)
open FalconQ64.Spec.DirectSigner (AttemptCtx saltLen saltAtt)
open FalconQ64.Math.CandidateDist (degOf)
open FalconQ64.Math.FullGaussian (attV distV)
open FalconQ64.Math.FullTransfer (Comparison beta_gt candidate_bound_nonneg)
open FalconQ64.Math.FullLeaf (betaN delta)

variable {xof : Spec.Expand.Xof} {tabs : Spec.Expand.Tables} {Pw : ℕ → ℤ} {S : Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey}

/-- Candidate integer paths before the range check and reconstruction. -/
theorem path_V (v : Variant)
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (tg : Target) :
    Comparison (betaN (degOf n)) (2 * (n : ℝ) * delta (degOf n))
      ((streamDist (bytes v t.n)).map (path v S t tg)) (distV S t tg) := by
  rw [path_dist v hS]
  exact law_V v hS tg

/-- Keep the unused suffix with the operational outcome. A fresh suffix
can be drawn first on both sides without changing its joint distribution. -/
theorem run_V (v : Variant)
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (st : SignTarget) (r : ℕ) :
    Comparison (betaN (degOf n)) (2 * (n : ℝ) * delta (degOf n))
      ((streamDist (bytes v t.n + r)).map (run v S t st))
      ((attV S t st).bind fun o => (streamDist r).map (SignLoop.Attempt.done o)) := by
  rw [run_dist v hS, DirectBlockDist.bind_map_comm (attQd v S t st) (streamDist r)
    SignLoop.Attempt.done, DirectBlockDist.bind_map_comm (attV S t st) (streamDist r)
    SignLoop.Attempt.done]
  exact Comparison.bind (beta_gt _) (candidate_bound_nonneg n) _ _ _
    (fun z => (att_V v hS st).map (beta_gt _) (fun o => SignLoop.Attempt.done o z))

/-- An attempt including salt generation and hash-dependent target selection. -/
theorem attemptOut_V (v : Variant)
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (ctx : AttemptCtx) (r : ℕ) :
    Comparison (betaN (degOf n)) (2 * (n : ℝ) * delta (degOf n))
      ((streamDist (saltLen + bytes v t.n + r)).map (attemptOut v S t ctx))
      (saltAtt (attV S t) ctx) := by
  rw [attemptOut_dist v hS]
  exact FullTransfer.salted (beta_gt _) (candidate_bound_nonneg n) (att_V v hS) ctx

/-- The byte-level adaptive transcript retains every retry. The missing
target convention is the common rejection rule. -/
theorem trace_V (v : Variant)
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (req : List CandidateOutcome → Option AttemptCtx) (N r : ℕ) :
    Comparison (betaN (degOf n)) ((N : ℝ) * (2 * n) * delta (degOf n))
      ((Theorem5.callStreams N (saltLen + bytes v t.n + r)).map
        (trace v S t req .retry (some .retry) N []))
      ((transcriptDist req (saltAtt (attV S t)) .retry N).map some) := by
  rw [trace_dist v hS]
  exact (FullTransfer.transcript_Q_V (att_V v hS) req .retry N).map (beta_gt _) some

end FalconQ64.Math.FullRegular
