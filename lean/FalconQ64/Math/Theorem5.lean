/-
The ideal attempt distribution and the pseudorandom streams of the attempts in the transcript statements (clauses (2) and (3)
of `theorem5_direct_rust`).

* `attP`: the ideal path distribution `distP` of `Math/CandidateDist.lean` pushed through the common output
  map `candidateMap` (`Spec.Output.candidateOutcome`, with the failure symbol when some leaf fails
  the integer-part range check); the reference distribution `P` of `distribution.tex` §`sec:direct-transfer`.
* `callStreams N len`: `N` independent uniform pseudorandom streams of `len` bytes (one per attempt in
  `Math.DirectCandidate`).
* Support and finiteness helpers for the transcript distribution `transcriptDist req att pad N` of
  `Spec/PathDist.lean` (adaptive request rule `req`: next target from the earlier public
  observations, `none` = stop, padded with `pad`).

Paper: `distribution.tex` (proof of `thm:main`: "pad an experiment that stops early with common
deterministic outputs"); `signing.tex` Algorithm `alg:sign`, line `ln:retry`.
Rust: `signing/mod.rs` `sample_candidate`, `retry_candidate`, `sign_in_domain` (the Rust-level
statements are in `Refine/`, with the SHAKE model hypothesis).
-/
import FalconQ64.Math.BoundedCandidate
import FalconQ64.Cert.CommonTail
import FalconQ64.Math.BoundedAdaptiveConsts
import FalconQ64.Spec.Output
import FalconQ64.Spec.SignAttempt

set_option autoImplicit false

namespace FalconQ64.Math.Theorem5

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.WalkDist FalconQ64.Spec.PathDist
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Spec.Output (CandidateOutcome candidateOutcome)
open FalconQ64.Math.CandidateDist FalconQ64.Math.Adaptive FalconQ64.Spec.SignAttempt
open Filter
open scoped ENNReal Topology

/-! ### Targets, output map, attempts -/

/-- Ideal attempt distribution (ideal path distribution, implemented output map). -/
noncomputable def attP (S : Tables) (t : Storage.ExpandedKey) {n : ℕ} (f g F G : Poly n)
    (st : SignTarget) : PMF CandidateOutcome :=
  (distP f g F G st.tg).map (candidateMap S t st)

variable {xof : Spec.Expand.Xof} {tabs : Spec.Expand.Tables} {Pw : ℕ → ℤ} {S : Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey}

/-! ### Helpers -/

section k4

open FalconQ64.Math.StreamWalk

theorem k4_attemptKernel_finite {T O : Type} (req : List O → Option T) (att : T → PMF O) (pad : O)
    (hatt : ∀ st, (att st).support.Finite) (h : List O) :
    (attemptKernel req att pad h).support.Finite := by
  cases hr : req h with
  | none => rw [attemptKernel_stop _ _ _ _ hr, PMF.support_pure]; exact Set.finite_singleton _
  | some st => rw [attemptKernel_some _ _ _ _ _ hr]; exact hatt st

theorem k4_transcript_mono {T O : Type} (req : List O → Option T) (att att' : T → PMF O) (pad : O)
    (N : ℕ) (hs : ∀ st, (att st).support ⊆ (att' st).support) :
    (transcriptDist req att pad N).support ⊆ (transcriptDist req att' pad N).support := by
  refine k4_seqDist_support_mono _ _ _ _ fun h _ => ?_
  intro x hx
  cases hr : req h with
  | none => rw [attemptKernel_stop _ _ _ _ hr] at hx ⊢; exact hx
  | some st => rw [attemptKernel_some _ _ _ _ _ hr] at hx ⊢; exact hs st hx

/-! #### Sequential distributions of a constant kernel -/

theorem k4_seqDist_const {α : Type} (κ0 : PMF α) : ∀ (m : ℕ) (pre pre' : List α),
    seqDist (fun _ => κ0) m pre = seqDist (fun _ => κ0) m pre'
  | 0, _, _ => rfl
  | m + 1, pre, pre' => by
    show κ0.bind (fun z => (seqDist (fun _ => κ0) m (pre ++ [z])).map (List.cons z)) =
      κ0.bind (fun z => (seqDist (fun _ => κ0) m (pre' ++ [z])).map (List.cons z))
    congr 1
    funext z
    rw [k4_seqDist_const κ0 m (pre ++ [z]) (pre' ++ [z])]

end k4

/-! ### Independent pseudorandom streams -/

/-- `N` independent uniform pseudorandom streams of `len` bytes each (`seqDist`, constant kernel), one per attempt
in `Math.DirectCandidate`. -/
noncomputable def callStreams (N len : ℕ) : PMF (List (List ℕ)) :=
  seqDist (fun _ => streamDist len) N []

end FalconQ64.Math.Theorem5
