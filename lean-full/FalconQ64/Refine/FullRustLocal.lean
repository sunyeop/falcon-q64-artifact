/-
Equal public and ideal experiment laws under extension at unreachable
histories. No probability is paid for a change at such a history. The
case of no issued calls is handled separately, without a default key.
-/
import FalconQ64.Refine.FullRustReach

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Public

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk)
open FalconQ64.Math FalconQ64.Math.FullQueryProcess FalconQ64.Math.FullSigningQueries
open FalconQ64.Math.ForgeryBound (lamTable)
open FalconQ64.Cert.FullQueryLoss (lossLimit)
open FalconQ64.Refine.RustQueries (Reply)

variable {Ω : Type} {n : ℕ} (p : Public Ω n) (read : p.Reader) (q : ℕ) (d : Ω)

theorem reference_complete :
    p.reference q = (p.complete read q d).reference q := by
  unfold reference stoppedCalls PathDist.experiment
  apply bind_congr_support
  intro ω hω
  apply congrArg (PMF.map (Prod.mk ω))
  apply stopped_congr_live
  intro obs hr hlen hstop
  have hl : p.Live read q ω obs := ⟨hω, hlen, hstop, Or.inl hr⟩
  unfold referenceTrace idealLaw Experiment.returned
  rw [p.key_at read q d ω (p.live_starts read q ω obs hl), p.representative_at read q d ω obs hl]
  rfl

theorem api_at (ω : Ω) (obs : List Reply) (hl : p.Live read q ω obs) :
    p.api read ω obs = (p.complete read q d).api (p.completedReader read q d) ω obs := by
  have he : (p.complete read q d).input ω = p.input ω := by
    change p.input (p.owner q d ω) = _
    rw [p.owner_self q d ω (p.live_starts read q ω obs hl)]
  funext row
  unfold api observe
  rw [he, p.ask_at read q d ω obs hl]
  rfl

noncomputable def conditional (ω : Ω) : PMF (Option (Ω × List Reply)) :=
  (queryTapes (tapes (p.experiment.key ω) 0) q).map fun rows => p.evaluate read (ω, rows)

theorem queries_bind : p.queries read q = p.coins.bind (p.conditional read q) := by
  unfold queries Experiment.environments PathDist.experiment
  rw [PMF.map_bind]
  apply bind_congr_support
  intro ω _
  rw [PMF.map_comp]
  rfl

private theorem silent (ω : Ω) (hs : q = 0 ∨ p.stop ω [] = true) :
    p.conditional read q ω = PMF.pure (some (ω, [])) := by
  let z := some (ω, ([] : List Reply))
  let μ := queryTapes (tapes (p.experiment.key ω) 0) q
  refine (map_congr_support μ (fun rows => p.evaluate read (ω, rows))
    (Function.const _ z) ?_).trans (PMF.map_const _ _)
  intro rows hr
  have hl : rows.length = q := seqDist_length _ _ _ _ hr
  cases rows with
  | nil => rfl
  | cons row rows =>
    have halt := hs.resolve_left (by rw [← hl]; simp)
    simp [evaluate, feedback, halt, z]

private theorem idle (ω : Ω) (hω : ω ∈ p.coins.support) (hs : ¬ p.Starts q ω) :
    q = 0 ∨ p.stop ω [] = true := by
  by_cases hq : q = 0
  · exact Or.inl hq
  · exact Or.inr (Bool.eq_true_of_not_eq_false fun h0 => hs ⟨hω, Nat.pos_of_ne_zero hq, h0⟩)

theorem queries_complete :
    p.queries read q = (p.complete read q d).queries (p.completedReader read q d) q := by
  rw [queries_bind, queries_bind]
  apply bind_congr_support
  intro ω hω
  by_cases starts : p.Starts q ω
  · unfold conditional
    rw [p.key_at read q d ω starts]
    apply map_congr_support
    intro rows hr
    unfold evaluate
    exact congrArg (Option.map (Prod.mk ω)) (feedback_congr_live
      (p.api read ω) ((p.complete read q d).api (p.completedReader read q d) ω)
      (p.stop ω) _ q (fun obs hobs hlen hc =>
        p.api_at read q d ω obs ⟨hω, hlen, hc, Or.inr hobs⟩) rows hr)
  · have hs := p.idle q ω hω starts
    exact (p.silent read q ω hs).trans
      ((p.complete read q d).silent (p.completedReader read q d) q ω hs).symm

theorem no_queries (h : ¬ ∃ ω, p.Starts q ω) :
    p.queries read q = (p.reference q).map some := by
  rw [p.queries_bind]
  unfold reference stoppedCalls PathDist.experiment
  rw [PMF.map_bind]
  apply bind_congr_support
  intro ω hω
  have hs := p.idle q ω hω (fun ha => h ⟨ω, ha⟩)
  rw [p.silent read q ω hs]
  have he : stopped (p.referenceTrace ω) (p.stop ω) q [] = PMF.pure [] := by
    rcases hs with rfl | hs
    · rfl
    · cases q <;> simp [stopped, hs]
  simp only [he, PMF.pure_map]

/-- Access to the original stopped law is sufficient. The proof neither
queries the hash after a stop nor assumes termination there. -/
theorem theorem5_on_calls (p : Public Ω n) (hn : n = 512 ∨ n = 1024)
    (hX : XofStreams p.X) (hc : ClearOk) (read : p.Reader) (q : ℕ) (hq : q ≤ 2^64)
    (h : p.OnCalls read q) (F : Set (Ω × List Reply)) (lam : ℝ)
    (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : prob (p.reference q) F ≤ (2 : ℝ)^(-lam)) :
    prob (p.queries read q) (includeErrors F) ≤ (2 : ℝ)^(-(lam - lossLimit n)) := by
  by_cases has : ∃ ω, p.Starts q ω
  · obtain ⟨d, hd⟩ := has
    have ha := p.completed_assumptions read q d hd h
    rw [p.reference_complete read q d, reference_eq _ ha] at hideal
    rw [p.queries_complete read q d]
    exact (p.complete read q d).theorem5 hn hX hc ha (p.completedReader read q d)
      q hq F lam hlam hideal
  · have he : some ⁻¹' includeErrors F = F := by
      ext y
      exact ⟨fun h => h y rfl, fun hy w hw => Option.some.inj hw ▸ hy⟩
    rw [p.no_queries read q has, FullRegular.prob_map, he]
    have hlo : 0 ≤ lossLimit n := by unfold lossLimit; split <;> norm_num
    exact hideal.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))

end FalconQ64.Refine.FullRust.Public
