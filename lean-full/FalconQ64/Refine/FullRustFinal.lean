/-
Proposition 3 and the final loss with assumptions only at reached signing
queries. The invocation outcome uses the exact retry count of sign_prepared
also when the computation ended in checked arithmetic failure.
-/
import FalconQ64.Refine.FullRustLocal
import FalconQ64.Refine.CheckedGuarantee

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Public

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk)
open FalconQ64.Math FalconQ64.Math.FullQueryProcess FalconQ64.Math.FullSigningQueries
open FalconQ64.Math.ForgeryBound (lamTable)
open FalconQ64.Cert.FullQueryLoss (lossLimit)
open FalconQ64.Refine.RustQueries (Reply)

variable {Ω : Type} {n : ℕ} (p : Public Ω n) (read : p.Reader) (q : ℕ)

theorem single_at (ω : Ω) (obs : List Reply) (hl : p.Live read q ω obs) :
    p.single read ω obs =
      (p.complete read q ω).single (p.completedReader read q ω) ω obs := by
  unfold single
  rw [p.api_at read q ω ω obs hl, p.key_at read q ω ω (p.live_starts read q ω obs hl)]

theorem singleTrace_at (ω : Ω) (obs : List Reply) (hl : p.Live read q ω obs) :
    p.singleTrace read ω obs =
      (p.complete read q ω).singleTrace (p.completedReader read q ω) ω obs := by
  have hs := p.live_starts read q ω obs hl
  have he : (p.complete read q ω).input ω = p.input ω := by
    change p.input (p.owner q ω ω) = _
    rw [p.owner_self q ω ω hs]
  unfold singleTrace measured
  rw [p.key_at read q ω ω hs, he, p.ask_at read q ω ω obs hl]
  rfl

/-- Both full ideal and translated single-call distributions. CallBound
gives all tails, summability and the mean bound 1/(1-11/5000). -/
structure CallGuarantee (p : Public Ω n) (read : p.Reader) (ω : Ω) (obs : List Reply) :
    Prop where
  ideal_first : prob (idealLaw (p.experiment.returned ω) p.X (p.experiment.M ω) obs)
    {.retry} < FullRetry.firstLimit n
  ideal_cost : FullRetry.CallBound (p.referenceTrace ω obs 0)
  ideal_accept : prob (p.referenceTrace ω obs 0) {x | ∃ sig, x.2 = .accept sig} = 1
  api : FullRetry.ApiSuccess n (p.single read ω obs)
  actual : FullRetry.PublicSuccess (p.singleTrace read ω obs)
  measured : ∀ row ∈ (FullRetry.rowDist (tapes (p.experiment.key ω) 0)).support,
    WithSource.Measured (WithSource.fromRow read.get row) (p.input ω).raw (p.ask ω obs)
      (p.measured read ω obs row)

private theorem measurement_exists (hn : n = 512 ∨ n = 1024)
    (hX : XofStreams p.X) (hc : ClearOk) (h : p.Assumptions) (read : p.Reader)
    (ω : Ω) (obs : List Reply) (row : List (List ℕ))
    (hr : row ∈ (FullRetry.rowDist (tapes (p.experiment.key ω) 0)).support) :
    WithSource.Measured (WithSource.fromRow read.get row) (p.input ω).raw (p.ask ω obs)
      (WithSource.measurement (WithSource.fromRow read.get row) (p.input ω).raw (p.ask ω obs)) := by
  have hx := p.measured_exact hX hc h read ω obs (start n hn) row hr
  rw [hx.eq]
  exact hx

theorem measured_at (p : Public Ω n) (hn : n = 512 ∨ n = 1024)
    (hX : XofStreams p.X) (hc : ClearOk) (read : p.Reader) (q : ℕ) (h : p.OnCalls read q)
    (ω : Ω) (obs : List Reply) (hl : p.Live read q ω obs)
    (row : List (List ℕ)) (hr : row ∈ (FullRetry.rowDist (tapes (p.experiment.key ω) 0)).support) :
    WithSource.Measured (WithSource.fromRow read.get row) (p.input ω).raw (p.ask ω obs)
      (p.measured read ω obs row) := by
  have hs := p.live_starts read q ω obs hl
  have ha := p.completed_assumptions read q ω hs h
  have he : (p.complete read q ω).input ω = p.input ω := by
    change p.input (p.owner q ω ω) = _
    rw [p.owner_self q ω ω hs]
  have hx := (p.complete read q ω).measurement_exists hn hX hc ha
    (p.completedReader read q ω) ω obs row
  rw [p.key_at read q ω ω hs, he, p.ask_at read q ω ω obs hl] at hx
  unfold measured
  exact hx hr

theorem proposition3_on_calls (p : Public Ω n) (hn : n = 512 ∨ n = 1024)
    (hX : XofStreams p.X) (hc : ClearOk) (read : p.Reader) (q : ℕ) (h : p.OnCalls read q)
    (ω : Ω) (obs : List Reply) (hl : p.Live read q ω obs) :
    p.CallGuarantee read ω obs := by
  let e := p.experiment
  have hs := p.live_starts read q ω obs hl
  have ha := p.completed_assumptions read q ω hs h
  let c := p.complete read q ω
  let r := p.completedReader read q ω
  have hi := FullRetry.signing_success (e.returned ω) (e.paths ω) (e.paths_bound ω) p.X
    (e.M ω obs) (h.terminates ω obs hl) (h.one_query ω obs hl)
  obtain ⟨_, hj⟩ := p.ideal_at read q h ω obs hl
  refine ⟨hi.first_ideal, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hj]
    exact hi.ideal
  · rw [hj]
    exact hi.ideal_accept
  · rw [p.single_at read q ω obs hl]
    exact c.proposition3 hn hX hc ha r ω obs
  · rw [p.singleTrace_at read q ω obs hl]
    exact c.measured_success hn hX hc ha r ω obs
  · exact p.measured_at hn hX hc read q h ω obs hl

theorem failure_on_calls (p : Public Ω n) (hn : n = 512 ∨ n = 1024)
    (hX : XofStreams p.X) (hc : ClearOk) (read : p.Reader) (q : ℕ) (h : p.OnCalls read q) :
    prob (p.queries read q) (includeErrors {x | FullRetry.failedHistory x.2}) ≤
      (q : ℝ) * (1 / 2^868) := by
  by_cases has : ∃ ω, p.Starts q ω
  · obtain ⟨d, hd⟩ := has
    rw [p.queries_complete read q d]
    exact (p.complete read q d).failure hn hX hc (p.completed_assumptions read q d hd h)
      (p.completedReader read q d) q
  · rw [p.no_queries read q has, FullRegular.prob_map]
    unfold reference stoppedCalls PathDist.experiment
    apply FullRegular.prob_bind_le
    intro ω hω
    have he : stopped (p.referenceTrace ω) (p.stop ω) q [] = PMF.pure [] := by
      cases q with
      | zero => rfl
      | succ j =>
        have hc : p.stop ω [] = true := Bool.eq_true_of_not_eq_false fun h0 =>
          has ⟨ω, hω, Nat.zero_lt_succ j, h0⟩
        simp [stopped, hc]
    simp only [he, PMF.pure_map]
    have hem : (ω, ([] : List Reply)) ∉ some ⁻¹'
        includeErrors {x | FullRetry.failedHistory x.2} := by
      intro hx
      simpa [FullRetry.failedHistory] using hx _ rfl
    rw [prob, PMF.toOuterMeasure_pure_apply, ite_eq_right hem, ENNReal.toReal_zero]
    positivity

/-- One key is used throughout registration, all actual public calls
and the conditional comparison. The SHAKE term remains additive in
probability and does not change the fresh-stream loss in bits. -/
theorem full_guarantee (p : Public Ω n) (hn : n = 512 ∨ n = 1024)
    (hX : XofStreams p.X) (hc : ClearOk) (read : p.Reader) (q : ℕ) (hq : q ≤ 2^64)
    (h : p.OnCalls read q) (F : Set (Ω × List Reply)) (lam : ℝ)
    (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : prob (p.reference q) F ≤ (2 : ℝ)^(-lam)) :
    (∀ ω, Installed (p.input ω) (p.experiment.key ω)) ∧
    (∀ ω obs, p.Live read q ω obs → p.CallGuarantee read ω obs) ∧
    prob (p.queries read q) (includeErrors {x | FullRetry.failedHistory x.2}) ≤
      (q : ℝ) * (1 / 2^868) ∧
    prob (p.queries read q) (includeErrors F) ≤ (2 : ℝ)^(-(lam - lossLimit n)) ∧
    prob (p.deployed q) (includeErrors F) ≤
      (2 : ℝ)^(-(lam - lossLimit n)) + p.streamAdvantage read q (includeErrors F) := by
  have hb := p.theorem5_on_calls hn hX hc read q hq h F lam hlam hideal
  exact ⟨p.experiment.installed, p.proposition3_on_calls hn hX hc read q h,
    p.failure_on_calls hn hX hc read q h, hb,
    (p.deployed_event_le read q _).trans (add_le_add hb le_rfl)⟩

end FalconQ64.Refine.FullRust.Public
