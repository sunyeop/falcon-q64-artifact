/-
The strict evaluator and the unbounded target rule used for signing.
Termination is an explicit hash assumption on supported salts only.
-/
import FalconQ64.Math.FullTransferStrict
import FalconQ64.Math.FullTransferTape
import FalconQ64.Math.QueryHash

set_option autoImplicit false

namespace FalconQ64.Math.FullRegular

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.DirectSigner (AttemptCtx saltLen saltAtt)
open FalconQ64.Math.ForgeryBound (ReturnedKey)

variable {xof : Spec.Expand.Xof} {tabs : Spec.Expand.Tables} {Pw : ℕ → ℤ} {S : Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey}

/-- An adaptive observer supplies a deterministic padding outcome after
stopping. Padding consumes no further bytes. -/
theorem trace_strict_dist (v : Variant)
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (req : List CandidateOutcome → Option AttemptCtx) (ht : TargetsDefined req)
    (pad : CandidateOutcome) (N r : ℕ) :
    (Theorem5.callStreams N (saltLen + bytes v t.n + r)).map (trace v S t req pad none N []) =
      (transcriptDist req (saltAtt (attQd v S t)) pad N).map some := by
  have hL : saltLen ≤ saltLen + bytes v t.n + r := by omega
  rw [trace_strict_map v S t req pad ht hL N .retry]
  cases v
  · exact DirectCandidate.attempt_transcript_dist S t req pad hS N r
  · exact IndependentCandidate.attempt_transcript_dist S t req pad hS N r

/-- Strict evaluation returns a transcript on every supported tape.
This excludes a stuck traversal while permitting a signing failure
recorded as an outcome within that transcript. -/
theorem trace_strict_returns (v : Variant)
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (req : List CandidateOutcome → Option AttemptCtx) (ht : TargetsDefined req)
    (pad : CandidateOutcome) (N r : ℕ) (tps : List (List ℕ))
    (hs : tps ∈ (Theorem5.callStreams N (saltLen + bytes v t.n + r)).support) :
    ∃ os ∈ (transcriptDist req (saltAtt (attQd v S t)) pad N).support,
      trace v S t req pad none N [] tps = some os := by
  let tr := trace v S t req pad none N []
  have hmem : tr tps ∈
      ((Theorem5.callStreams N (saltLen + bytes v t.n + r)).map tr).support := by
    rw [PMF.support_map]
    exact ⟨tps, hs, rfl⟩
  unfold tr at hmem
  rw [trace_strict_dist v hS req ht, PMF.support_map] at hmem
  obtain ⟨os, ho, he⟩ := hmem
  exact ⟨os, ho, he.symm⟩

/-- A representative chosen adaptively from the entire past attempt
record. Hashing each fresh salt uses the unbounded decoder. -/
noncomputable def contexts (k : ReturnedKey n) (X : List ℕ → ℕ → ℕ)
    (M : List CandidateOutcome → List ℕ) (hist : List CandidateOutcome) : AttemptCtx :=
  QueryHash.context k X (M hist)

theorem targetsDefined_contexts (k : ReturnedKey n) (X : List ℕ → ℕ → ℕ)
    (M : List CandidateOutcome → List ℕ)
    (ht : ∀ hist, QueryHash.Terminates k X (M hist)) :
    TargetsDefined (some ∘ contexts k X M) := by
  intro hist ctx hc salt hs
  have he : contexts k X M hist = ctx := Option.some.inj hc
  obtain ⟨K, cs, hK⟩ := ht hist salt hs
  rw [← he, contexts, QueryHash.context, SignLoop.hashToPointUnbounded_eq_of_some hK]
  exact ⟨_, rfl⟩

/-- Dispatch to the regularity predicate of the actual mode. -/
def attemptsRegular : Variant → Tables → Storage.ExpandedKey →
    (List CandidateOutcome → Option AttemptCtx) → List (List ℕ) → List CandidateOutcome → Prop
  | .shared => DirectSigner.AttemptsRegular
  | .independent80 => IndependentSigner.AttemptsRegular

/-- A sequence of fresh tapes for which the strict evaluator returns a
transcript and all its reached candidate paths satisfy the reconstruction
precondition. Arithmetic failure as a public outcome remains possible. -/
def regularExecution (v : Variant) (S : Tables) (t : Storage.ExpandedKey)
    (req : List CandidateOutcome → AttemptCtx) (N : ℕ) (tps : List (List ℕ)) : Prop :=
  ∃ os, trace v S t (some ∘ req) .retry none N [] tps = some os ∧
    attemptsRegular v S t (some ∘ req) tps os

theorem regularExecution_of_supported (v : Variant)
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (req : List CandidateOutcome → AttemptCtx) (ht : TargetsDefined (some ∘ req))
    (N r : ℕ) (tps : List (List ℕ))
    (hs : tps ∈ (Theorem5.callStreams N (saltLen + bytes v t.n + r)).support)
    (hg : ¬ IrregularStreams v S t req N [] tps) :
    regularExecution v S t req N tps := by
  obtain ⟨os, _, hos⟩ := trace_strict_returns v hS _ ht .retry N r tps hs
  have hn : t.n = 512 ∨ t.n = 1024 := by
    rw [CandidateDist.tn_eq hS]
    exact hS.key.deg
  have hlen : ∀ z ∈ tps, z.length = saltLen + bytes v t.n + r := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    exact (StreamWalk.streamDist_support_length _ _ (seqDist_supported _ _ _ _ hs i hi)).1
  have hr := attemptsRegular_of_not_irregular v hn req r N tps
    (seqDist_length _ _ _ _ hs).ge hlen os hos hg
  refine ⟨os, hos, ?_⟩
  cases v <;> exact hr

end FalconQ64.Math.FullRegular
