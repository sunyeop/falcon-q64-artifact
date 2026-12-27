/-
The two stream implementations of SamplerZAC as laws on attempts. Dispatch
only at operations that differ: block size, deterministic traversal, and path
law. The adaptive exceptional-event argument is then common.
-/
import FalconQ64.Math.DirectCandidate
import FalconQ64.Math.IndependentCandidate
import FalconQ64.Math.FullTransferMode
import FalconQ64.Math.FullTransferStream

set_option autoImplicit false

namespace FalconQ64.Math.FullRegular

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.SignAttempt (SignTarget)
open FalconQ64.Spec.DirectSigner (NoReconException AttemptCtx saltLen saltAtt)

noncomputable def path : Variant → Tables → Storage.ExpandedKey → Target → List ℕ → List ℤ
  | .shared => DirectCandidate.candPath
  | .independent80 => IndependentCandidate.candPath

def attemptOut (v : Variant) (S : Tables) (t : Storage.ExpandedKey) :
    AttemptCtx → List ℕ → CandidateOutcome := CandidateStream.attemptOut (run v S t)

/-- This event is tested on the candidate path, before the public output map. -/
def AttemptIrregular (v : Variant) (S : Tables) (t : Storage.ExpandedKey)
    (ctx : AttemptCtx) (z : List ℕ) : Prop :=
  ∃ st, ctx (z.take saltLen) = some st ∧ ¬ regular v S t st (z.drop saltLen)

/-- A signed request can change after the current observation. In particular,
retries remain part of the history and the current tape determines the salt. -/
def IrregularStreams (v : Variant) (S : Tables) (t : Storage.ExpandedKey)
    (req : List CandidateOutcome → AttemptCtx) : ℕ → List CandidateOutcome → List (List ℕ) → Prop :=
  anyHit (fun hist => AttemptIrregular v S t (req hist)) (fun hist => attemptOut v S t (req hist))

variable {xof : Spec.Expand.Xof} {tabs : Spec.Expand.Tables} {Pw : ℕ → ℤ} {S : Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey}

/-- Both traversals consume exactly the fixed-size sampler prefix, even
when a caller supplies extra bytes. -/
theorem stream_regular_iff (v : Variant) (S : Tables) (t : Storage.ExpandedKey)
    (hn : t.n = 512 ∨ t.n = 1024) (st : SignTarget) (u rest : List ℕ)
    (hu : u.length = bytes v t.n) :
    regular v S t st (u ++ rest) ↔ NoReconException t.n (path v S t st.tg u) := by
  cases v
  · obtain ⟨out, s, hd, _⟩ := DirectCandidate.directStreamAttempt_path S t hn st u rest hu
    constructor
    · exact fun hreg => hreg _ _ _ hd
    · intro hreg _ _ _ he
      rw [hd] at he
      cases he
      exact hreg
  · obtain ⟨out, s, hd, _⟩ := IndependentCandidate.directStreamAttempt_path S t hn st u rest hu
    constructor
    · exact fun hreg => hreg _ _ _ hd
    · intro hreg _ _ _ he
      rw [hd] at he
      cases he
      exact hreg

theorem path_dist (v : Variant)
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (tg : Target) :
    (streamDist (bytes v t.n)).map (path v S t tg) = law v S t tg := by
  cases v
  · exact DirectCandidate.candPath_dist hS tg
  · exact IndependentCandidate.candPath_dist hS tg

/-- The output and unused suffix jointly. The suffix stays uniform and
independent of rejection, failure or acceptance. -/
theorem run_dist (v : Variant)
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (st : SignTarget) (r : ℕ) :
    (streamDist (bytes v t.n + r)).map (run v S t st) =
      (attQd v S t st).bind fun o => (streamDist r).map (SignLoop.Attempt.done o) := by
  cases v
  · exact DirectCandidate.directStreamAttempt_splits hS st r
  · exact IndependentCandidate.directStreamAttempt_splits hS st r

theorem run_outcome_dist (v : Variant)
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (st : SignTarget) (r : ℕ) :
    (streamDist (bytes v t.n + r)).map (DirectCandidate.attemptOutcome ∘ run v S t st) =
      attQd v S t st :=
  CandidateStream.outcome_dist (bytes v t.n) (run v S t) (attQd v S t)
    (run_dist v hS) st r

theorem attemptOut_dist (v : Variant)
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (ctx : AttemptCtx) (r : ℕ) :
    (streamDist (saltLen + bytes v t.n + r)).map (attemptOut v S t ctx) =
      saltAtt (attQd v S t) ctx := by
  cases v
  · exact DirectCandidate.attemptOut_dist S t hS ctx r
  · exact IndependentCandidate.attemptOut_dist S t hS ctx r

theorem trace_dist (v : Variant)
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (req : List CandidateOutcome → Option AttemptCtx) (N r : ℕ) :
    (Theorem5.callStreams N (saltLen + bytes v t.n + r)).map
        (trace v S t req .retry (some .retry) N []) =
      (transcriptDist req (saltAtt (attQd v S t)) .retry N).map some := by
  cases v
  · exact DirectCandidate.transcript_clause2 hS req N r
  · exact IndependentCandidate.transcript_clause2 hS req N r

/-! ### Defined observations and the exceptional event -/

section Trace

variable (v : Variant) (S : Tables) (t : Storage.ExpandedKey)
  (req : List CandidateOutcome → AttemptCtx)

private theorem trace_zero (miss : Option CandidateOutcome) (hist : List CandidateOutcome)
    (tps : List (List ℕ)) : trace v S t (some ∘ req) .retry miss 0 hist tps = some [] := by
  cases v <;> rfl

private theorem trace_succ (miss : Option CandidateOutcome) (N : ℕ)
    (hist : List CandidateOutcome) (tps : List (List ℕ)) :
    trace v S t (some ∘ req) .retry miss (N + 1) hist tps =
      match req hist ((tps.headD []).take saltLen) with
      | none =>
        match miss with
        | none => none
        | some o =>
          (trace v S t (some ∘ req) .retry miss N (hist ++ [o]) tps.tail).map (o :: ·)
      | some st =>
        match run v S t st ((tps.headD []).drop saltLen) with
        | .done o _ =>
          (trace v S t (some ∘ req) .retry miss N (hist ++ [o]) tps.tail).map (o :: ·)
        | _ => none := by
  cases v <;> rfl

/-- If the strict transcript succeeded, the next recorded value is the
one selected by the deterministic tape, and the retry-on-missing version
takes precisely the same first step. -/
private theorem trace_step (N : ℕ) (hist : List CandidateOutcome) (tps : List (List ℕ))
    (os : List CandidateOutcome)
    (hos : trace v S t (some ∘ req) .retry none (N + 1) hist tps = some os) :
    let o := attemptOut v S t (req hist) (tps.headD [])
    ∃ tail, trace v S t (some ∘ req) .retry none N (hist ++ [o]) tps.tail = some tail ∧
      o :: tail = os ∧
      trace v S t (some ∘ req) .retry (some .retry) (N + 1) hist tps =
        (trace v S t (some ∘ req) .retry (some .retry) N (hist ++ [o]) tps.tail).map (o :: ·) := by
  rw [trace_succ] at hos
  dsimp only [attemptOut, CandidateStream.attemptOut]
  rw [trace_succ]
  cases ht : req hist ((tps.headD []).take saltLen) with
  | none => simp only [ht] at hos; cases hos
  | some st =>
    cases hd : run v S t st ((tps.headD []).drop saltLen) with
    | done o rest =>
      simp only [ht, hd, Option.map_eq_some_iff] at hos
      obtain ⟨tail, htail, he⟩ := hos
      simp only [hd, DirectCandidate.attemptOutcome]
      exact ⟨tail, htail, he, trivial⟩
    | stop => simp only [ht, hd] at hos; cases hos
    | stuck => simp only [ht, hd] at hos; cases hos

theorem trace_of_defined :
    ∀ N hist tps os, trace v S t (some ∘ req) .retry none N hist tps = some os →
      trace v S t (some ∘ req) .retry (some .retry) N hist tps = some os := by
  intro N
  induction N with
  | zero =>
    intro hist tps os he
    rw [trace_zero] at he ⊢
    exact he
  | succ N ih =>
    intro hist tps os he
    obtain ⟨tail, ht, rfl, hn⟩ := trace_step v S t req N hist tps os he
    rw [hn, ih _ _ _ ht]
    rfl

/-- Every coordinate of every reached attempt is in range on the
complement of `IrregularStreams`. The theorem accounts for the fact that
the next request may depend on the retry history. -/
private theorem regular_on_trace :
    ∀ (N : ℕ) (hist : List CandidateOutcome) (tps : List (List ℕ)) (os : List CandidateOutcome),
      N ≤ tps.length →
      trace v S t (some ∘ req) .retry none N hist tps = some os →
      ¬ IrregularStreams v S t req N hist tps →
      ∀ p, p < os.length → ∀ z, tps[p]? = some z → ∀ st,
        req (hist ++ os.take p) (z.take saltLen) = some st →
        regular v S t st (z.drop saltLen) := by
  intro N
  induction N with
  | zero =>
    intro hist tps os _ hos _ p hp
    rw [trace_zero] at hos
    obtain rfl := Option.some.inj hos
    simp at hp
  | succ N ih =>
    intro hist tps os hlen hos hgood
    cases tps with
    | nil => simp at hlen
    | cons z zs =>
      let o := attemptOut v S t (req hist) z
      change ¬ (AttemptIrregular v S t (req hist) z ∨
        IrregularStreams v S t req N (hist ++ [o]) zs) at hgood
      obtain ⟨hfirst, hrest⟩ := not_or.mp hgood
      obtain ⟨tail, ht, he, _⟩ := trace_step v S t req N hist (z :: zs) os hos
      change o :: tail = os at he
      subst os
      intro p hp w hw st hst
      cases p with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hw
        subst w
        simp only [List.take_zero, List.append_nil] at hst
        exact Classical.byContradiction (fun hnot => hfirst ⟨st, hst, hnot⟩)
      | succ p =>
        have hlen' : N ≤ zs.length := by simp only [List.length_cons] at hlen; omega
        refine ih (hist ++ [o]) zs tail hlen' ht hrest p (by simpa using hp) w hw st ?_
        simpa only [List.take_succ_cons, List.append_assoc, List.singleton_append] using hst

end Trace

/-- The shape used by the Rust coupling. The proof needs only the number
of tapes and the fact that a strict transcript was returned. -/
theorem attemptsRegular_of_not_irregular (v : Variant) (_hn : t.n = 512 ∨ t.n = 1024)
    (req : List CandidateOutcome → AttemptCtx) (r N : ℕ) (tps : List (List ℕ))
    (hlen : N ≤ tps.length) (_hstreams : ∀ z ∈ tps, z.length = saltLen + bytes v t.n + r)
    (os : List CandidateOutcome)
    (hos : trace v S t (some ∘ req) .retry none N [] tps = some os)
    (hgood : ¬ IrregularStreams v S t req N [] tps) :
    ∀ i, i < os.length → ∀ z, tps[i]? = some z → ∀ ctx, (some ∘ req) (os.take i) = some ctx →
      ∀ st, ctx (z.take saltLen) = some st → regular v S t st (z.drop saltLen) := by
  intro i hi z hz ctx hctx st hst
  have he : req (os.take i) = ctx := Option.some.inj hctx
  exact regular_on_trace v S t req N [] tps os hlen hos hgood i hi z hz st (by simpa [he] using hst)

end FalconQ64.Math.FullRegular
