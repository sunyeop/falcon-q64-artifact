/-
A strict tape evaluator stops with none when the salt has no target.
On supported salts where the hash-to-point computation returns a target,
the retry-on-missing convention has no effect. The argument covers adaptive
stopping, arbitrary deterministic padding and extra unused streams.
-/
import FalconQ64.Math.FullTransferMode
import FalconQ64.Math.StreamWalk
import FalconQ64.Math.Theorem5

set_option autoImplicit false

namespace FalconQ64.Math.FullRegular

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.SignAttempt (SignTarget)
open FalconQ64.Spec.DirectSigner (AttemptCtx saltLen)

variable (v : Variant) (S : Tables) (t : Storage.ExpandedKey)
  (req : List CandidateOutcome → Option AttemptCtx) (pad : CandidateOutcome)

/-- A stopped policy need not choose another target. For a live request,
totality is required only for salts with positive probability. -/
def TargetsDefined : Prop :=
  ∀ hist ctx, req hist = some ctx →
    ∀ salt ∈ (streamDist saltLen).support, ∃ st, ctx salt = some st

private theorem supported_salt {L : ℕ} (hL : saltLen ≤ L) {z : List ℕ}
    (hz : z ∈ (streamDist L).support) :
    z.take saltLen ∈ (streamDist saltLen).support := by
  obtain ⟨hlen, hall⟩ := StreamWalk.streamDist_support_length _ _ hz
  have hlen' : (z.take saltLen).length = saltLen := by
    rw [List.length_take, hlen, min_eq_left hL]
  rw [PMF.mem_support_iff, streamDist_apply, ite_eq_left ⟨hlen',
    fun b hb => hall b (List.mem_of_mem_take hb)⟩]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (by norm_num))

private theorem stopped_step (miss : Option CandidateOutcome) (N : ℕ)
    (hist : List CandidateOutcome) (tps : List (List ℕ)) (hr : req hist = none) :
    trace v S t req pad miss (N + 1) hist tps =
      (trace v S t req pad miss N (hist ++ [pad]) tps).map (pad :: ·) := by
  cases v
  · simp only [trace, DirectSigner.directAttemptTranscript, hr]
  · simp only [trace, IndependentSigner.directAttemptTranscript, hr]

private theorem live_step (miss : Option CandidateOutcome) (N : ℕ)
    (hist : List CandidateOutcome) (z : List ℕ) (rest : List (List ℕ))
    (ctx : AttemptCtx) (st : SignTarget)
    (hr : req hist = some ctx) (hs : ctx (z.take saltLen) = some st) :
    trace v S t req pad miss (N + 1) hist (z :: rest) =
      match run v S t st (z.drop saltLen) with
      | .done o _ => (trace v S t req pad miss N (hist ++ [o]) rest).map (o :: ·)
      | _ => none := by
  cases v
  · simp only [trace, run, DirectSigner.directAttemptTranscript, hr, List.headD_cons,
      List.tail_cons, hs]
    cases DirectSigner.directStreamAttempt S t st (z.drop saltLen) <;> rfl
  · simp only [trace, run, IndependentSigner.directAttemptTranscript, hr, List.headD_cons,
      List.tail_cons, hs]
    cases IndependentSigner.directStreamAttempt S t st (z.drop saltLen) <;> rfl

/-- No fallback can be reached with these salts. This statement concerns
the evaluator, before averaging over outcomes or projecting replies. -/
theorem trace_strict_on_support (ht : TargetsDefined req)
    {L : ℕ} (hL : saltLen ≤ L) (fallback : CandidateOutcome) :
    ∀ (N M : ℕ), N ≤ M → ∀ hist pre tps,
      tps ∈ (seqDist (fun _ => streamDist L) M pre).support →
      trace v S t req pad none N hist tps =
        trace v S t req pad (some fallback) N hist tps := by
  intro N
  induction N with
  | zero => intro M _ hist pre tps _; cases v <;> rfl
  | succ N ih =>
    intro M hM hist pre tps hsup
    cases hr : req hist with
    | none =>
      rw [stopped_step v S t req pad _ _ _ _ hr, stopped_step v S t req pad _ _ _ _ hr,
        ih M (by omega) (hist ++ [pad]) pre tps hsup]
    | some ctx =>
      cases M with
      | zero => omega
      | succ M =>
        rw [seqDist] at hsup
        obtain ⟨z, hz, hrst⟩ := (PMF.mem_support_bind_iff _ _ _).mp hsup
        rw [PMF.support_map] at hrst
        obtain ⟨rest, hrest, rfl⟩ := hrst
        obtain ⟨st, hs⟩ := ht hist ctx hr _ (supported_salt hL hz)
        rw [live_step v S t req pad _ _ _ _ _ ctx st hr hs,
          live_step v S t req pad _ _ _ _ _ ctx st hr hs]
        cases run v S t st (z.drop saltLen) with
        | done o _ =>
          exact congrArg (Option.map (o :: ·))
            (ih M (by omega) (hist ++ [o]) (pre ++ [z]) rest hrest)
        | stop | stuck => rfl

theorem trace_strict_map (ht : TargetsDefined req) {L : ℕ} (hL : saltLen ≤ L)
    (N : ℕ) (fallback : CandidateOutcome) :
    (Theorem5.callStreams N L).map (trace v S t req pad none N []) =
      (Theorem5.callStreams N L).map (trace v S t req pad (some fallback) N []) := by
  simp only [← PMF.bind_pure_comp]
  apply bind_congr_support
  intro tps hs
  exact congrArg PMF.pure
    (trace_strict_on_support v S t req pad ht hL fallback N N le_rfl [] [] tps hs)

end FalconQ64.Math.FullRegular
