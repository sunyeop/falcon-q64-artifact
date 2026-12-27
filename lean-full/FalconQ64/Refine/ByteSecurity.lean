/-
Security of the fresh mathematical byte test with explicit checked
errors. The deterministic Rust code uses the very same test under
the labeled SHAKE input law. No universal tape reader is used here.
-/
import FalconQ64.Refine.ByteExecution

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Public

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Math FalconQ64.Math.FullQueryProcess FalconQ64.Math.FullSigningQueries
open FalconQ64.Math.FullRetry (rowDist failedHistory executeWithExit)
open FalconQ64.Math.ForgeryBound (lamTable)
open FalconQ64.Cert.FullQueryLoss (lossLimit)
open FalconQ64.Refine.RustQueries (Reply)

variable {Ω : Type} {n : ℕ} (p : Public Ω n)

theorem freshBytes_failure (h : p.Assumptions) (q : ℕ) :
    prob (p.freshBytes q) (includeErrors {x | failedHistory x.2}) ≤
      (q : ℝ) * (1 / 2^868) := by
  let e := p.experiment
  have hb := FullRetry.execution_failure_of_tv_slack e.coins e.returned e.paths e.paths_bound
    e.X e.M h.terminates h.one_query (fun ω => tapes (e.key ω) 0)
    p.byteOut (fun _ => byteUpdate) (fun _ => ()) e.stop p.byte_tv q
  refine (p.byteEvent_le h q {x | failedHistory x.2}).trans
    ((add_le_add hb le_rfl).trans ?_)
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hlt : byteBudget n ≤ 1 / 2^1700 := by
    rw [show 1 / (2 : ℝ)^(1700 : ℕ) = 2^(-(1700 : ℝ)) by
      rw [Real.rpow_neg (by norm_num), one_div]
      norm_num]
    exact (byteBudget_le n).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  exact (add_le_add le_rfl hlt).trans_eq (sub_add_cancel _ _)

theorem freshBytes_bound (hn : n = 512 ∨ n = 1024) (h : p.Assumptions)
    (q : ℕ) (hq : q ≤ 2^64) (F : Set (Ω × List Reply)) (lam : ℝ)
    (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : prob (p.reference q) F ≤ (2 : ℝ)^(-lam)) :
    prob (p.freshBytes q) (includeErrors F) ≤ (2 : ℝ)^(-(lam - lossLimit n)) := by
  let e := p.experiment
  have hcost : (q : ℝ) * byteBudget n ≤ (2 : ℝ)^(-(1718 : ℝ)) := by
    have hq' : (q : ℝ) ≤ (2 : ℝ) ^ (64 : ℕ) := by exact_mod_cast hq
    refine (mul_le_mul hq' (byteBudget_le n) (by unfold byteBudget; positivity)
      (by positivity)).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    exact le_of_eq (by norm_num)
  rw [p.reference_eq h] at hideal
  refine (p.byteEvent_le h q F).trans ((add_le_add le_rfl hcost).trans ?_)
  rw [execution_eq]
  exact stateful_stopped_with_slack n hn e.coins e.returned e.paths e.paths_bound e.X e.M
    h.terminates h.one_query p.byteSteps (fun _ => ()) p.byte_tv e.stop q hq F lam hlam.2 hideal

theorem byteReply_count (ω : Ω) (obs : List Reply)
    (row : List (List ℕ)) (y : Reply) (hy : p.byteReply ω obs row = some y) :
    y.2 ≤ lastCounter := by
  unfold byteReply CheckedExact.response at hy
  split at hy
  · contradiction
  · cases Option.some.inj hy
    let t := (p.experiment.key ω).mathKey.t
    have h := CheckedExact.count_lt p.X t (p.byteInput ω obs) (CheckedExact.rowAt row)
    change CheckedExact.count p.X t (p.byteInput ω obs) (CheckedExact.rowAt row) ≤ lastCounter
    unfold lastCounter
    omega

/-- The row returns the measured first-stop pair unless a reached
reconstruction overflows. The check includes the last u64 counter. -/
theorem byte_mismatch (h : p.Assumptions) (ω : Ω) (obs : List Reply) :
    prob (rowDist (tapes (p.experiment.key ω) 0)) {row |
      let x := executeWithExit (p.byteOut ω obs) (byteUpdate obs) 0 lastCounter () row
      p.byteReply ω obs row ≠ some (result x.1.2, x.1.1)} ≤ (2 : ℝ)^(-(1782 : ℝ)) := by
  let tape := tapes (p.experiment.key ω) 0
  let bad := {row | ¬ callSafe (p.byteOut ω) byteUpdate (p.byteSafe ω) obs 0 () row}
  have hb : prob (rowDist tape) bad ≤ byteBudget n :=
    call_fault tape (p.byteOut ω) byteUpdate (p.byteSafe ω)
      (by unfold byteBudget; positivity) (byteBudget_rec n) (p.byteFault_le ω)
      (fun ys => p.byteRetry_le ω ys (h.terminates ω ys) (h.one_query ω ys))
      obs 0 () _ []
  refine le_trans ?_ (hb.trans (byteBudget_le n))
  suffices ∀ A, (∀ row ∈ (rowDist tape).support, row ∈ A → row ∈ bad) →
      prob (rowDist tape) A ≤ prob (rowDist tape) bad by
    apply this
    intro row hr he hs
    exact he (p.byteReply_of_safe ω obs () row (seqDist_length _ _ _ _ hr) hs)
  intro A ha
  rw [FullRegular.prob_congr_support _ A (A ∩ (rowDist tape).support)
    (fun _ hz => ⟨fun hx => ⟨hx, hz⟩, And.left⟩)]
  exact TargetCoset.a6_prob_mono _ fun row hr => ha row hr.2 hr.1

theorem freshBytes_success (h : p.Assumptions) (ω : Ω) (obs : List Reply) :
    FullRetry.ApiSuccess n
      ((rowDist (tapes (p.experiment.key ω) 0)).map (p.byteReply ω obs)) ∧
    FullRetry.PublicSuccess (FullRetry.publicTrace (p.byteSteps ω obs) ()) := by
  let e := p.experiment
  exact ⟨FullRetry.api_success_of_tv (e.returned ω) (e.paths ω) (e.paths_bound ω)
    e.X (e.M ω obs) (h.terminates ω obs) (h.one_query ω obs) (tapes (e.key ω) 0)
    (p.byteOut ω obs) (byteUpdate obs) (p.byte_tv ω obs) () (p.byteReply ω obs)
    (fun row _ => p.byteReply_count ω obs row) (p.byte_mismatch h ω obs),
    FullRetry.public_success_of_tv (e.returned ω) (e.paths ω) (e.paths_bound ω)
      e.X (e.M ω obs) (h.terminates ω obs) (h.one_query ω obs)
      _ (p.byte_tv ω obs) _⟩

end FalconQ64.Refine.FullRust.Public
