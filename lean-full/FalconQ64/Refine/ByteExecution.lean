/-
Run the same byte test with ideal streams. The arithmetic overflow set
is retained in the observable event. All estimates in this file work
without a supplier of readers representing arbitrary uniform tapes.
-/
import FalconQ64.Refine.ByteTrial

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Public

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Math FalconQ64.Math.FullQueryProcess FalconQ64.Math.FullSigningQueries
open FalconQ64.Math.FullRetry (rowDist failedHistory executeWithExit)
open FalconQ64.Math.ForgeryBound (lamTable)
open FalconQ64.Cert.FullQueryLoss (lossLimit)
open FalconQ64.Refine.RustQueries (Reply)

variable {Ω : Type} {n : ℕ} (p : Public Ω n)

/-- The exact mathematical tape law, including the missing-response event. -/
noncomputable def freshBytes (q : ℕ) : PMF (Option (Ω × List Reply)) :=
  (p.experiment.environments q).map p.byteObservation

noncomputable def byteRun (x : Ω × List (List (List ℕ))) : Ω × List Reply :=
  (x.1, executeQueries (p.byteOut x.1) byteUpdate (p.stop x.1) [] () x.2)

def byteRunSafe : Set (Ω × List (List (List ℕ))) :=
  {x | queriesSafe (p.byteOut x.1) byteUpdate (p.byteSafe x.1) (p.stop x.1) [] () x.2}

theorem byteRun_law (q : ℕ) :
    (p.experiment.environments q).map p.byteRun =
    execution p.coins (fun ω => tapes (p.experiment.key ω) 0) p.byteOut
      (fun _ => byteUpdate) (fun _ => ()) p.stop q := by
  unfold execution Experiment.environments PathDist.experiment
  rw [PMF.map_bind]
  congr 1
  funext ω
  rw [PMF.map_comp, PMF.map_comp]
  rfl

theorem byteObservation_of_safe (q : ℕ) (x : Ω × List (List (List ℕ)))
    (hx : x ∈ (p.experiment.environments q).support) (hg : x ∈ p.byteRunSafe) :
    p.byteObservation x = some (p.byteRun x) := by
  have hl : ∀ row ∈ x.2, row.length = lastCounter + 1 := by
    rw [Experiment.environments, PathDist.experiment, PMF.support_bind] at hx
    obtain ⟨ω, _, hx'⟩ := Set.mem_iUnion₂.mp hx
    rw [PMF.support_map] at hx'
    obtain ⟨rows, hr, rfl⟩ := hx'
    exact queryTapes_rows _ _ _ hr
  have he := feedback_of_safe (p.byteReply x.1) (p.byteOut x.1) byteUpdate
    (p.byteSafe x.1) (p.stop x.1) [] () x.2 hg hl (p.byteReply_of_safe x.1)
  change (feedback (p.byteReply x.1) (p.stop x.1) [] x.2).map (Prod.mk x.1) = _
  rw [he]
  rfl

open Math.ReconstructionError (exponent)

noncomputable def byteBudget (n : ℕ) : ℝ :=
  5000/4989 * (2 : ℝ)^(-exponent n)

theorem byteBudget_rec (n : ℕ) :
    (2 : ℝ)^(-exponent n) + 11/5000 * byteBudget n ≤ byteBudget n := by
  unfold byteBudget
  exact le_of_eq (by ring)

theorem byteBudget_le (n : ℕ) : byteBudget n ≤ (2 : ℝ)^(-(1782 : ℝ)) := by
  refine (mul_le_mul_of_nonneg_right ReconstructionExecution.multiplier_le (by positivity :
    0 ≤ (2 : ℝ)^(-exponent n))).trans ?_
  rw [← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold exponent
  split <;> norm_num

theorem byteFault_le (ω : Ω) (obs : List Reply) (i : ℕ) (s : Unit) :
    prob (tapes (p.experiment.key ω) 0) {z | ¬ p.byteSafe ω obs i s z} ≤
    (2 : ℝ)^(-exponent n) := by
  refine (TargetCoset.a6_prob_mono _ ?_).trans
    (Refine.ReconstructionError.overflow_le (p.experiment.key ω) p.X (p.byteInput ω obs))
  exact fun _ h => not_not.mp h

theorem byteRetry_le (ω : Ω) (obs : List Reply)
    (ht : QueryHash.Terminates (p.experiment.returned ω) p.X (p.experiment.M ω obs))
    (hp : FullRetry.OneQueryBound (p.experiment.returned ω) (p.experiment.paths ω) p.X
      (p.experiment.M ω obs)) (i : ℕ) (s : Unit) :
    prob (tapes (p.experiment.key ω) 0) {z | p.byteOut ω obs i s z = .retry} ≤ 11 / 5000 := by
  have hs := (p.byte_success ω obs ht hp).first.le.trans (FullRetry.firstLimit_le n)
  have hb := (QueryRetry.retry_le_noSignature _).trans hs
  unfold byteSteps at hb
  rw [FullRetry.tapeStep_marginal, FullRegular.prob_map] at hb
  exact hb

theorem byteRun_error (h : p.Assumptions) (q : ℕ) :
    prob (p.experiment.environments q) p.byteRunSafeᶜ ≤ (q : ℝ) * byteBudget n := by
  unfold Experiment.environments PathDist.experiment
  apply FullRegular.prob_bind_le
  intro ω _
  rw [FullRegular.prob_map]
  exact queries_fault (tapes (p.experiment.key ω) 0) (p.byteOut ω) byteUpdate
    (p.byteSafe ω) (by unfold byteBudget; positivity) (byteBudget_rec n)
    (p.byteFault_le ω) (fun obs => p.byteRetry_le ω obs (h.terminates ω obs) (h.one_query ω obs))
    (p.stop ω) [] () q []

/-- No transcript is lost by conditioning on a returned response. -/
theorem byteEvent_le (h : p.Assumptions) (q : ℕ) (F : Set (Ω × List Reply)) :
    prob (p.freshBytes q) (includeErrors F) ≤
      prob (execution p.coins (fun ω => tapes (p.experiment.key ω) 0) p.byteOut
        (fun _ => byteUpdate) (fun _ => ()) p.stop q) F + (q : ℝ) * byteBudget n := by
  rw [← p.byteRun_law q]
  exact (lifted_event_le _ _ _ _ (p.byteObservation_of_safe q) F).trans
    (add_le_add le_rfl (p.byteRun_error h q))

theorem freshBytes_error (h : p.Assumptions) (q : ℕ) :
    prob (p.freshBytes q) {none} ≤ (q : ℝ) * byteBudget n := by
  have he : includeErrors (∅ : Set (Ω × List Reply)) = {none} := by
    apply Set.ext
    rintro (_ | ⟨ω, ys⟩) <;> simp [includeErrors]
  have hle := p.byteEvent_le h q ∅
  rw [he] at hle
  simpa [prob] using hle

end FalconQ64.Refine.FullRust.Public
