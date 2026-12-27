/-
Only reached hash calls are required to terminate. A history is queried
if it belongs to the support of either oracle, the adversary has not
stopped and its length is below the query limit. The two sets of prefixes
are generated separately, without combining replies from different games.
-/
import FalconQ64.Refine.FullRustMeasured
import FalconQ64.Math.FullReachable

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Public

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Math FalconQ64.Math.FullQueryProcess FalconQ64.Math.FullSigningQueries
open FalconQ64.Refine.RustQueries (Reply)

variable {Ω : Type} {n : ℕ} (p : Public Ω n)

/-- A total extension outside the queried prefixes. The second branch is
unreachable under the local assumptions, as shown by ideal_at. -/
noncomputable def geometric (μ : PMF CandidateOutcome) : PMF FullRetry.Reply := by
  classical
  exact if h : prob μ {.retry} < 1 then FullRetry.ordinaryTrace μ h
    else PMF.pure (0, .arithmeticFailure)

noncomputable def referenceTrace (ω : Ω) : Traces :=
  fun obs _ => geometric (idealLaw (p.experiment.returned ω) p.X (p.experiment.M ω) obs)

noncomputable def reference (q : ℕ) : PMF (Ω × List Reply) :=
  stoppedCalls p.coins p.referenceTrace p.stop q

theorem reference_eq (h : p.Assumptions) (q : ℕ) :
    p.reference q = p.experiment.idealQueries h q := by
  have he : p.referenceTrace = p.experiment.idealTraces h := by
    funext ω obs i
    have hr := ideal_retry_lt (p.experiment.returned ω) (p.experiment.paths ω)
      (p.experiment.paths_bound ω) p.X (p.experiment.M ω) (h.terminates ω) (h.one_query ω) obs
    unfold referenceTrace geometric
    rw [dite_eq_left hr]
    rfl
  rw [reference, he]
  rfl

/-- The two prefix sets reflect actual support of the conditional next
reply under the uniform stream experiment and the ideal signer. -/
def Live (read : p.Reader) (q : ℕ) (ω : Ω) (obs : List Reply) : Prop :=
  ω ∈ p.coins.support ∧ obs.length < q ∧ p.stop ω obs = false ∧
    (Reach (traceNext (p.referenceTrace ω)) (p.stop ω) obs ∨
      Reach (tapedNext (p.api read ω) (tapes (p.experiment.key ω) 0)) (p.stop ω) obs)

/-- No quantifier over off-support keys, past stops or unreachable inputs.
Every supported salt can be drawn on the first attempt of such a call. -/
structure OnCalls (read : p.Reader) (q : ℕ) : Prop where
  terminates : ∀ ω obs, p.Live read q ω obs →
    QueryHash.Terminates (p.experiment.returned ω) p.X (p.experiment.M ω obs)
  one_query : ∀ ω obs, p.Live read q ω obs →
    FullRetry.OneQueryBound (p.experiment.returned ω) (p.experiment.paths ω) p.X
      (p.experiment.M ω obs)

theorem onCalls_of_all (h : p.Assumptions) (read : p.Reader) (q : ℕ) : p.OnCalls read q :=
  ⟨fun ω obs _ => h.terminates ω obs, fun ω obs _ => h.one_query ω obs⟩

theorem ideal_at (read : p.Reader) (q : ℕ) (h : p.OnCalls read q)
    (ω : Ω) (obs : List Reply) (hl : p.Live read q ω obs) :
    let μ := idealLaw (p.experiment.returned ω) p.X (p.experiment.M ω) obs
    ∃ hr : prob μ {.retry} < 1, ∀ i, p.referenceTrace ω obs i = FullRetry.ordinaryTrace μ hr := by
  let k := p.experiment.returned ω
  let Q := p.experiment.paths ω
  intro μ
  have hr : prob μ {.retry} < 1 :=
    ideal_retry_lt k Q (p.experiment.paths_bound ω) p.X (fun _ => p.experiment.M ω obs)
      (fun _ => h.terminates ω obs hl) (fun _ => h.one_query ω obs hl) []
  refine ⟨hr, fun i => ?_⟩
  change geometric μ = _
  unfold geometric
  rw [dite_eq_left hr]

def Starts (q : ℕ) (ω : Ω) : Prop :=
  ω ∈ p.coins.support ∧ 0 < q ∧ p.stop ω [] = false

theorem live_initial (read : p.Reader) (q : ℕ) (ω : Ω) (hs : p.Starts q ω) :
    p.Live read q ω [] :=
  ⟨hs.1, hs.2.1, hs.2.2, Or.inl .start⟩

theorem live_starts (read : p.Reader) (q : ℕ) (ω : Ω) (obs : List Reply)
    (hl : p.Live read q ω obs) : p.Starts q ω :=
  ⟨hl.1, Nat.zero_lt_of_lt hl.2.1,
    hl.2.2.2.elim (fun h => h.first hl.2.2.1) (fun h => h.first hl.2.2.1)⟩

/-- If any call is made, supply initially stopped environments with a
valid but unused input. Each environment that makes a call keeps its own
key. Only off-path questions are replaced there, by its first question. -/
noncomputable def owner (q : ℕ) (defaultEnv ω : Ω) : Ω := by
  classical
  exact if p.Starts q ω then ω else defaultEnv

noncomputable def complete (read : p.Reader) (q : ℕ) (defaultEnv : Ω) : Public Ω n := by
  classical
  exact ⟨p.coins, p.X, p.preparation, fun ω => p.input (p.owner q defaultEnv ω),
    fun ω obs => if p.Live read q ω obs then p.ask ω obs else p.ask (p.owner q defaultEnv ω) [],
    p.stop⟩

variable (read : p.Reader) (q : ℕ) (d : Ω)

theorem owner_starts (hd : p.Starts q d) (ω : Ω) :
    p.Starts q (p.owner q d ω) := by
  unfold owner
  split
  · assumption
  · exact hd

theorem owner_self (ω : Ω) (hs : p.Starts q ω) : p.owner q d ω = ω := by
  unfold owner
  rw [ite_eq_left hs]

noncomputable def completedReader : (p.complete read q d).Reader :=
  ⟨read.get, fun ω => read.delivers (p.owner q d ω)⟩

theorem key_at (ω : Ω) (hs : p.Starts q ω) :
    (p.complete read q d).experiment.key ω = p.experiment.key ω := by
  change p.experiment.key (p.owner q d ω) = _
  rw [p.owner_self q d ω hs]

theorem ask_at (ω : Ω) (obs : List Reply) (hl : p.Live read q ω obs) :
    (p.complete read q d).ask ω obs = p.ask ω obs := by
  simp only [complete, ite_eq_left hl]

theorem representative_at (ω : Ω) (obs : List Reply) (hl : p.Live read q ω obs) :
    (p.complete read q d).experiment.M ω obs = p.experiment.M ω obs := by
  let c := p.complete read q d
  change message p.X (c.experiment.key ω) SignEntry.domain (c.ask ω obs).raw = _
  rw [show c.experiment.key ω = p.experiment.key ω from
    p.key_at read q d ω (p.live_starts read q ω obs hl), p.ask_at read q d ω obs hl]
  rfl

theorem live_input (hd : p.Starts q d) (ω : Ω) (obs : List Reply) :
    ∃ ys, p.Live read q (p.owner q d ω) ys ∧
      (p.complete read q d).experiment.M ω obs = p.experiment.M (p.owner q d ω) ys := by
  by_cases hl : p.Live read q ω obs
  · rw [p.owner_self q d ω (p.live_starts read q ω obs hl)]
    exact ⟨obs, hl, p.representative_at read q d ω obs hl⟩
  · refine ⟨[], p.live_initial read q _ (p.owner_starts q d hd ω), ?_⟩
    have he : (p.complete read q d).ask ω obs = p.ask (p.owner q d ω) [] := by
      simp only [complete, ite_eq_right hl]
    change message p.X (p.experiment.key (p.owner q d ω)) SignEntry.domain
      ((p.complete read q d).ask ω obs).raw = _
    rw [he]
    rfl

/-- The completed representation satisfies the original pointwise API.
The extension changes no executed signing call. -/
theorem completed_assumptions (hd : p.Starts q d) (h : p.OnCalls read q) :
    (p.complete read q d).Assumptions := by
  constructor
  · intro ω obs
    obtain ⟨ys, hy, he⟩ := p.live_input read q d hd ω obs
    rw [he]
    exact h.terminates _ _ hy
  · intro ω obs
    obtain ⟨ys, hy, he⟩ := p.live_input read q d hd ω obs
    rw [he]
    exact h.one_query _ _ hy

end FalconQ64.Refine.FullRust.Public
