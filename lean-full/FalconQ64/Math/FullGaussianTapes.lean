/-
Independent route from the deterministic mathematical sampler on uniform
bytes to the full-paper path, failure and attempt bounds. The conditional
comparison hypotheses of FullRetryComparison are all discharged here.
The transcript argument retains the key and the adversary's coins.
-/
import FalconQ64.Math.FullGaussianCoupling
import FalconQ64.Math.FullTransferLaw
import FalconQ64.Math.FullTransferTargets

set_option autoImplicit false
set_option exponentiation.threshold 2048

namespace FalconQ64.Math.FullGaussian

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.SignAttempt (SignTarget candidateMap)
open FalconQ64.Spec.DirectSigner (AttemptCtx directGamma saltAtt saltLen NoReconException)
open FalconQ64.Math.CandidateDist (degOf distP)
open FalconQ64.Math.ForgeryBound (ReturnedKey)
open FalconQ64.Math.GateEvents (signTargetOf signTargetOf_tg bad epsTable)
open FalconQ64.Math.IntegerReference (attInt)
open FalconQ64.Math.FullRegular (Variant bytes path run trace TargetsDefined)
open FalconQ64.Math.FullLeaf (betaN delta)
open FalconQ64.Math.FullTransfer (Comparison beta_gt gamma_gt)
open FalconQ64.Math.FullRetry (eventLimit tvLimit)
open FalconQ64.Cert.FullQueryLoss (omegaT omegaB omegaT_mem)

variable {n : ℕ}

/-- Q on complete paths, using only the candidate bytes. -/
noncomputable def bytePath (v : Variant) (k : ReturnedKey n) (tg : Target) : PMF (List ℤ) :=
  (streamDist (bytes v k.t.n)).map (path v k.S k.t tg)

/-- The common intermediate distribution has exactly the full path support
of P, and both likelihood moments converge. Both bounds here are in nats. -/
theorem byte_path_comparison (v : Variant) (k : ReturnedKey n) (tg : Target) :
    let Q := bytePath v k tg
    let V := distV k.S k.t tg
    let P := distP k.f k.g k.F k.G tg
    V.support = {z | z.length = 2*n} ∧ P.support = {z | z.length = 2*n} ∧
      Comparison (betaN (degOf n)) (2 * (n:ℝ) * delta (degOf n)) Q V ∧
      Comparison (directGamma (degOf n)) (xHat (degOf n)) V P := by
  obtain ⟨hv,hp⟩ := all_integer_paths k.setup tg
  exact ⟨hv,hp,FullRegular.path_V v k.setup tg,FullTransfer.candidate_V_P k.setup tg⟩

/-- Apply both changes of measure to the full exceptional event, before
range checks. Both coordinates of the signature point are included. -/
theorem byte_path_exception (v : Variant) (k : ReturnedKey n) (salt : List ℕ)
    (c : Fin n → Fin 12289) :
    prob (bytePath v k (signTargetOf k.t salt c).tg) (bad k.f k.g k.F k.G c) ≤
      eventLimit n (exceptionBound n) := by
  obtain ⟨_,_,hQ,hT⟩ := byte_path_comparison v k (signTargetOf k.t salt c).tg
  refine FullRetry.eventLimit_of_comparisons n hQ hT _ ?_
  rw [signTargetOf_tg k.setup salt c]
  exact (ideal_exception k.setup.key c).1

/-- An arbitrary unused suffix does not change the candidate observation. -/
theorem byte_outcome (v : Variant) (k : ReturnedKey n) (st : SignTarget) (r : ℕ) :
    (streamDist (bytes v k.t.n + r)).map
        (DirectCandidate.attemptOutcome ∘ run v k.S k.t st) =
      FullRetry.attempt k (bytePath v k) st := by
  rw [FullRegular.run_outcome_dist v k.setup, FullRetry.attempt, bytePath,
    FullRegular.path_dist v k.setup]
  rfl

theorem event_exception_le (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    eventLimit n (exceptionBound n) ≤ eventLimit n (epsTable n) := by
  obtain ⟨_,_,h₁,h₂⟩ := exception_rounding n hn
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (exceptionBound_nonneg n)
    (h₁.trans h₂).le (omegaT_mem (gamma_gt _) (beta_gt _)).1) (by positivity)

/-- One attempt before the checked counter. The coordinate-only exception
is used for translated-code agreement. It is distinct from a range failure
and from the full event in byte_path_exception. -/
theorem byte_attempt_bounds (v : Variant) (k : ReturnedKey n) (salt : List ℕ)
    (c : Fin n → Fin 12289) (r : ℕ) :
    let st := signTargetOf k.t salt c
    let R := (streamDist (bytes v k.t.n + r)).map
      (DirectCandidate.attemptOutcome ∘ run v k.S k.t st)
    tvPMF R (attInt k.S k.t k.f k.g k.F k.G st) ≤ tvLimit n ∧
      tvLimit n < 1 / 2^33 ∧
      prob R {.arithmeticFailure} ≤ eventLimit n (exceptionBound n) ∧
      eventLimit n (exceptionBound n) ≤ eventLimit n (epsTable n) ∧
      eventLimit n (epsTable n) < 1 / 2^869 ∧
      prob (bytePath v k st.tg) {zs | ¬ NoReconException k.t.n zs} ≤
        (2:ℝ)^(-(1783:ℝ)) := by
  intro st R
  have hQ : FullRetry.SamplerComparison k (bytePath v k) := FullRegular.path_V v k.setup
  have hT : FullRetry.TreeComparison k := FullTransfer.candidate_V_P k.setup
  have hn := k.setup.key.deg
  unfold R
  rw [byte_outcome]
  refine ⟨FullRetry.tv_at_target_of_comparisons k _ hQ hT st, FullRetry.tvLimit_lt n hn,
    ?_, event_exception_le n hn, FullRetry.arithmetic_limit_lt n hn,
    FullRetry.irregular_at_target_of_comparisons k _ hQ hT salt c⟩
  rw [FullRetry.attempt, FullRegular.prob_map]
  refine FullRetry.eventLimit_of_comparisons n (hQ st.tg) (hT st.tg) _ ?_
  simpa only [Theorem5.attP, FullRegular.prob_map, st] using ideal_arithmetic_failure k salt c

/-- Strict evaluator on fresh per-attempt tapes. Under TargetsDefined the
fallback for a missing transcript has probability zero. -/
noncomputable def byteTrace (v : Variant) (k : ReturnedKey n)
    (req : List CandidateOutcome → Option AttemptCtx) (N r : ℕ) : PMF (List CandidateOutcome) :=
  (Theorem5.callStreams N (saltLen + bytes v k.t.n + r)).map
    (fun tps => (trace v k.S k.t req .retry none N [] tps).getD [])

theorem byte_trace_eq (v : Variant) (k : ReturnedKey n)
    (req : List CandidateOutcome → Option AttemptCtx) (ht : TargetsDefined req) (N r : ℕ) :
    byteTrace v k req N r = transcriptDist req (saltAtt (FullRegular.attQd v k.S k.t)) .retry N := by
  have h := congrArg (fun p : PMF (Option (List CandidateOutcome)) => p.map (fun o => o.getD []))
    (FullRegular.trace_strict_dist v k.setup req ht .retry N r)
  rw [PMF.map_comp, PMF.map_comp] at h
  exact h.trans (PMF.map_id _)

private theorem byte_trace_V (v : Variant) (k : ReturnedKey n)
    (req : List CandidateOutcome → Option AttemptCtx) (ht : TargetsDefined req) (N r : ℕ) :
    Comparison (betaN (degOf n)) ((N:ℝ) * (2 * n) * delta (degOf n))
      (byteTrace v k req N r) (transcriptDist req (saltAtt (attV k.S k.t)) .retry N) := by
  have h := FullRegular.trace_V v k.setup req N r
  have hL : saltLen ≤ saltLen + bytes v k.t.n + r := by omega
  rw [← FullRegular.trace_strict_map v k.S k.t req .retry ht hL N .retry] at h
  let read : Option (List CandidateOutcome) → List CandidateOutcome := fun o => o.getD []
  have p := h.map (beta_gt _) read
  rw [PMF.map_comp, PMF.map_comp, show read ∘ some = id from rfl, PMF.map_id] at p
  exact p

variable {Ω : Type}

/-- A common environment can encode arbitrary coins and a key distribution.
The comparison keeps the environment paired with the complete transcript.
N counts attempts, including retries. -/
theorem joint_attempts (v : Variant) (μ : PMF Ω) (key : Ω → ReturnedKey n)
    (req : Ω → List CandidateOutcome → Option AttemptCtx)
    (ht : ∀ ω, TargetsDefined (req ω)) (N r : ℕ) :
    let Q := experiment μ fun w => byteTrace v (key w) (req w) N r
    let V := experiment μ fun w => transcriptDist (req w)
      (saltAtt (attV (key w).S (key w).t)) .retry N
    let P := experiment μ fun w => transcriptDist (req w)
      (saltAtt (Theorem5.attP (key w).S (key w).t (key w).f (key w).g (key w).F (key w).G)) .retry N
    Comparison (betaN (degOf n)) ((N:ℝ) * (2 * n) * delta (degOf n)) Q V ∧
      Comparison (directGamma (degOf n)) (N * xHat (degOf n)) V P := by
  have hδ := FullTransfer.delta_nonneg (degOf n)
  have hX := FullTransfer.xHat_nonneg (degOf n)
  exact ⟨Comparison.joint (beta_gt _) (by positivity) μ _ _ fun w =>
      byte_trace_V v (key w) (req w) (ht w) N r,
    Comparison.joint (gamma_gt _) (by positivity) μ _ _ fun w =>
      FullTransfer.transcript (gamma_gt _) hX (FullTransfer.attV_P (key w).setup) (req w) .retry N⟩

/-- Per-attempt divergence budgets are converted from nats to bits once,
in T and B. The additive reconstruction term is a probability. The event
can use the full attempt history along with the common key and coins. -/
theorem joint_event (v : Variant) (μ : PMF Ω) (key : Ω → ReturnedKey n)
    (req : Ω → List CandidateOutcome → Option AttemptCtx)
    (ht : ∀ ω, TargetsDefined (req ω)) (N r : ℕ) (E : Set (Ω × List CandidateOutcome)) :
    let Q := experiment μ fun w => byteTrace v (key w) (req w) N r
    let I := experiment μ fun w => transcriptDist (req w)
      (saltAtt (attInt (key w).S (key w).t (key w).f (key w).g (key w).F (key w).G)) .retry N
    let β : ℝ := betaN (degOf n)
    let γ : ℝ := directGamma (degOf n)
    let T := N * xHat (degOf n) / Real.log 2
    let B := (N:ℝ) * (2 * n) * delta (degOf n) / Real.log 2
    prob Q E ≤ (2:ℝ) ^ (omegaT γ β * T + omegaB β * B) *
      (prob I E + N * exceptionBound n) ^ omegaT γ β := by
  obtain ⟨hq,htree⟩ := joint_attempts v μ key req ht N r
  have hP := (adaptive_reconstruction μ key req .retry N E).1
  have h := FullSigningQueries.probability_preservation_bits (gamma_gt _) (beta_gt _)
    htree.support hq.support htree.summable hq.summable htree.bits hq.bits E hP
  refine h.trans_eq ?_
  simp only [omegaT,omegaB]
  rw [add_comm, mul_comm (1 - 1 / (betaN (degOf n) : ℝ))
    (1 - 1 / (directGamma (degOf n) : ℝ))]

end FalconQ64.Math.FullGaussian
