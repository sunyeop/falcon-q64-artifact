/-
The public requests that can be reached from independent bytes or from
the ideal integer Gaussian signer. These predicates do not quantify over
representations of arbitrary streams by an external state.
-/
import FalconQ64.Refine.ByteSecurity

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Public

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Math FalconQ64.Math.FullQueryProcess FalconQ64.Math.FullSigningQueries
open FalconQ64.Math.FullRetry (rowDist failedHistory executeWithExit)
open FalconQ64.Math.ForgeryBound (lamTable)
open FalconQ64.Cert.FullQueryLoss (lossLimit)
open FalconQ64.Refine.RustQueries (Reply)

variable {Ω : Type} {n : ℕ} (p : Public Ω n)

/-- The two prefix sets reflect actual support of the conditional next
reply under the uniform stream experiment and the ideal signer. -/
def ByteLive (q : ℕ) (ω : Ω) (obs : List Reply) : Prop :=
  ω ∈ p.coins.support ∧ obs.length < q ∧ p.stop ω obs = false ∧
    (Reach (traceNext (p.referenceTrace ω)) (p.stop ω) obs ∨
      Reach (tapedNext (p.byteReply ω) (tapes (p.experiment.key ω) 0)) (p.stop ω) obs)

/-- No quantifier over off-support keys, past stops or unreachable inputs.
Every supported salt can be drawn on the first attempt of such a call. -/
structure OnByteCalls (q : ℕ) : Prop where
  terminates : ∀ ω obs, p.ByteLive q ω obs →
    QueryHash.Terminates (p.experiment.returned ω) p.X (p.experiment.M ω obs)
  one_query : ∀ ω obs, p.ByteLive q ω obs →
    FullRetry.OneQueryBound (p.experiment.returned ω) (p.experiment.paths ω) p.X
      (p.experiment.M ω obs)

theorem byte_live_initial (q : ℕ) (ω : Ω) (hs : p.Starts q ω) :
    p.ByteLive q ω [] :=
  ⟨hs.1, hs.2.1, hs.2.2, Or.inl .start⟩

theorem byte_live_starts (q : ℕ) (ω : Ω) (obs : List Reply)
    (hl : p.ByteLive q ω obs) : p.Starts q ω :=
  ⟨hl.1, Nat.zero_lt_of_lt hl.2.1,
    hl.2.2.2.elim (fun h => h.first hl.2.2.1) (fun h => h.first hl.2.2.1)⟩

/-- If any call is made, supply initially stopped environments with a
valid but unused input. Each environment that makes a call keeps its own
key. Only off-path questions are replaced there, by its first question. -/
noncomputable def byte_complete (q : ℕ) (defaultEnv : Ω) : Public Ω n := by
  classical
  exact ⟨p.coins, p.X, p.preparation, fun ω => p.input (p.owner q defaultEnv ω),
    fun ω obs => if p.ByteLive q ω obs then p.ask ω obs else p.ask (p.owner q defaultEnv ω) [],
    p.stop⟩

variable (q : ℕ) (d : Ω)

theorem byte_key_at (ω : Ω) (hs : p.Starts q ω) :
    (p.byte_complete q d).experiment.key ω = p.experiment.key ω := by
  change p.experiment.key (p.owner q d ω) = _
  rw [p.owner_self q d ω hs]

theorem byte_ask_at (ω : Ω) (obs : List Reply) (hl : p.ByteLive q ω obs) :
    (p.byte_complete q d).ask ω obs = p.ask ω obs := by
  simp only [byte_complete, ite_eq_left hl]

theorem byte_representative_at (ω : Ω) (obs : List Reply) (hl : p.ByteLive q ω obs) :
    (p.byte_complete q d).experiment.M ω obs = p.experiment.M ω obs := by
  let c := p.byte_complete q d
  change message p.X (c.experiment.key ω) SignEntry.domain (c.ask ω obs).raw = _
  rw [show c.experiment.key ω = p.experiment.key ω from
    p.byte_key_at q d ω (p.byte_live_starts q ω obs hl), p.byte_ask_at q d ω obs hl]
  rfl

theorem byte_live_input (hd : p.Starts q d) (ω : Ω) (obs : List Reply) :
    ∃ ys, p.ByteLive q (p.owner q d ω) ys ∧
      (p.byte_complete q d).experiment.M ω obs = p.experiment.M (p.owner q d ω) ys := by
  by_cases hl : p.ByteLive q ω obs
  · rw [p.owner_self q d ω (p.byte_live_starts q ω obs hl)]
    exact ⟨obs, hl, p.byte_representative_at q d ω obs hl⟩
  · refine ⟨[], p.byte_live_initial q _ (p.owner_starts q d hd ω), ?_⟩
    have he : (p.byte_complete q d).ask ω obs = p.ask (p.owner q d ω) [] := by
      simp only [byte_complete, ite_eq_right hl]
    change message p.X (p.experiment.key (p.owner q d ω)) SignEntry.domain
      ((p.byte_complete q d).ask ω obs).raw = _
    rw [he]
    rfl

/-- The completed representation satisfies the original pointwise API.
The extension changes no executed signing call. -/
theorem byte_completed_assumptions (hd : p.Starts q d) (h : p.OnByteCalls q) :
    (p.byte_complete q d).Assumptions := by
  constructor
  · intro ω obs
    obtain ⟨ys, hy, he⟩ := p.byte_live_input q d hd ω obs
    rw [he]
    exact h.terminates _ _ hy
  · intro ω obs
    obtain ⟨ys, hy, he⟩ := p.byte_live_input q d hd ω obs
    rw [he]
    exact h.one_query _ _ hy

theorem byte_reference_complete :
    p.reference q = (p.byte_complete q d).reference q := by
  unfold reference stoppedCalls PathDist.experiment
  apply bind_congr_support
  intro ω hω
  apply congrArg (PMF.map (Prod.mk ω))
  apply stopped_congr_live
  intro obs hr hlen hstop
  have hl : p.ByteLive q ω obs := ⟨hω, hlen, hstop, Or.inl hr⟩
  unfold referenceTrace idealLaw Experiment.returned
  rw [p.byte_key_at q d ω (p.byte_live_starts q ω obs hl), p.byte_representative_at q d ω obs hl]
  rfl

theorem byte_reply_at (ω : Ω) (obs : List Reply) (hl : p.ByteLive q ω obs) :
    p.byteReply ω obs = (p.byte_complete q d).byteReply ω obs := by
  funext row
  unfold byteReply byteInput
  rw [p.byte_key_at q d ω (p.byte_live_starts q ω obs hl), p.byte_ask_at q d ω obs hl]
  rfl

noncomputable def byteConditional (ω : Ω) : PMF (Option (Ω × List Reply)) :=
  (queryTapes (tapes (p.experiment.key ω) 0) q).map fun rows => p.byteObservation (ω, rows)

theorem freshBytes_bind : p.freshBytes q = p.coins.bind (p.byteConditional q) := by
  unfold freshBytes Experiment.environments PathDist.experiment
  rw [PMF.map_bind]
  apply bind_congr_support
  intro ω _
  rw [PMF.map_comp]
  rfl

theorem byteSilent (ω : Ω) (hs : q = 0 ∨ p.stop ω [] = true) :
    p.byteConditional q ω = PMF.pure (some (ω, [])) := by
  let z := some (ω, ([] : List Reply))
  let μ := queryTapes (tapes (p.experiment.key ω) 0) q
  refine (map_congr_support μ (fun rows => p.byteObservation (ω, rows))
    (Function.const _ z) ?_).trans (PMF.map_const _ _)
  intro rows hr
  have hl : rows.length = q := seqDist_length _ _ _ _ hr
  cases rows with
  | nil => rfl
  | cons row rows =>
    have halt := hs.resolve_left (by rw [← hl]; simp)
    simp [byteObservation, CheckedExact.interpret, feedback, halt, z]

theorem byteIdle (ω : Ω) (hω : ω ∈ p.coins.support) (hs : ¬ p.Starts q ω) :
    q = 0 ∨ p.stop ω [] = true := by
  by_cases hq : q = 0
  · exact Or.inl hq
  · exact Or.inr (Bool.eq_true_of_not_eq_false fun h0 => hs ⟨hω, Nat.pos_of_ne_zero hq, h0⟩)

theorem byteQueries_complete :
    p.freshBytes q = (p.byte_complete q d).freshBytes q := by
  rw [freshBytes_bind, freshBytes_bind]
  apply bind_congr_support
  intro ω hω
  by_cases starts : p.Starts q ω
  · unfold byteConditional
    rw [p.byte_key_at q d ω starts]
    apply map_congr_support
    intro rows hr
    apply congrArg (Option.map (Prod.mk ω))
    exact feedback_congr_live (p.byteReply ω) ((p.byte_complete q d).byteReply ω)
      (p.stop ω) _ q (fun obs hobs hlen hc =>
        p.byte_reply_at q d ω obs ⟨hω, hlen, hc, Or.inr hobs⟩) rows hr
  · have hs := p.byteIdle q ω hω starts
    exact (p.byteSilent q ω hs).trans ((p.byte_complete q d).byteSilent q ω hs).symm

theorem byteQueries_none (h : ¬ ∃ ω, p.Starts q ω) :
    p.freshBytes q = p.coins.map (fun ω => some (ω, [])) := by
  rw [p.freshBytes_bind]
  apply bind_congr_support
  intro ω hω
  exact p.byteSilent q ω (p.byteIdle q ω hω (fun ha => h ⟨ω, ha⟩))

theorem byteQueries_vacuous (h : ¬ ∃ ω, p.Starts q ω) :
    p.freshBytes q = (p.reference q).map some := by
  rw [p.freshBytes_bind]
  unfold reference stoppedCalls PathDist.experiment
  rw [PMF.map_bind]
  apply bind_congr_support
  intro ω hω
  have hs := p.byteIdle q ω hω (fun ha => h ⟨ω, ha⟩)
  rw [p.byteSilent q ω hs]
  have he : stopped (p.referenceTrace ω) (p.stop ω) q [] = PMF.pure [] := by
    rcases hs with rfl | hs
    · rfl
    · cases q <;> simp [stopped, hs]
  simp only [he, PMF.pure_map]

end FalconQ64.Refine.FullRust.Public
