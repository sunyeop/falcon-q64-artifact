/-
Proposition 3 for the public entry point under the independent stream
assumption. A missing result is charged as a full counter budget for the
mean and is counted as failure. Reaching an error can therefore never
improve the success estimates.
-/
import FalconQ64.Refine.FullRustGuarantee
import FalconQ64.Refine.WithSourceCounter
import FalconQ64.Math.FullRetryAPISlack

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk)
open FalconQ64.Math FalconQ64.Math.FullQueryProcess
open FalconQ64.Math.FullRetry (rowDist executeWithExit failedHistory)
open FalconQ64.Refine.RustQueries (Reply)

variable {Ω : Type} {n : ℕ}

namespace Experiment
variable (e : Experiment Ω n)

theorem per_trial_bound (hX : XofStreams e.X) (hc : ClearOk) (h : e.HashAssumptions)
    (read : e.Reader) (ω : Ω) (obs : List Reply) (r : ℕ) (s : State n) :
    prob (tapes (e.key ω) 0) {z | ¬ e.validTrial read ω obs r s z} ≤
      (2 : ℝ)^(-(1783 : ℝ)) :=
  rawTrial_uniform_error_le (e.key ω) e.X hX hc (e.ask ω obs) e.domain
    (h.terminates ω obs) read.get (read.delivers ω)

theorem per_trial_retry (hX : XofStreams e.X) (hc : ClearOk) (h : e.HashAssumptions)
    (read : e.Reader) (ω : Ω) (obs : List Reply) (r : ℕ) (s : State n) :
    prob (tapes (e.key ω) 0) {z | e.publicResult read ω obs r s z = .retry} ≤
      11 / 5000 := by
  have hs := (e.proposition3 hX hc h read ω obs s).first.le.trans (FullRetry.firstLimit_le n)
  have hb := (QueryRetry.retry_le_noSignature _).trans hs
  unfold steps trial at hb
  rw [FullRetry.tapeStep_marginal, FullRegular.prob_map] at hb
  exact hb

private theorem one_call_budget :
    (2 : ℝ)^(-(1783 : ℝ)) + 11 / 5000 * (2 : ℝ)^(-(1782 : ℝ)) ≤
      (2 : ℝ)^(-(1782 : ℝ)) := by
  have he : (2 : ℝ)^(-(1782 : ℝ)) = 2 * (2 : ℝ)^(-(1783 : ℝ)) := by
    exact (show (2 : ℝ)^(-(1782 : ℝ)) = 2^(1 : ℝ) * (2 : ℝ)^(-(1783 : ℝ)) by
      rw [← Real.rpow_add (by norm_num)]
      norm_num).trans (by rw [Real.rpow_one])
  rw [he]
  linarith only [show 0 ≤ (2 : ℝ)^(-(1783 : ℝ)) by positivity]

theorem safe_call (hX : XofStreams e.X) (hc : ClearOk) (h : e.HashAssumptions)
    (read : e.Reader) (ω : Ω) (obs : List Reply) (s : State n) :
    prob (rowDist (tapes (e.key ω) 0)) {row |
      ¬ callSafe (e.publicResult read ω) (e.retained read ω) (e.validTrial read ω)
        obs 0 s row} ≤ (2 : ℝ)^(-(1782 : ℝ)) :=
  call_fault _ _ _ _ (by positivity) one_call_budget
    (e.per_trial_bound hX hc h read ω) (e.per_trial_retry hX hc h read ω)
    obs 0 s _ []

/-- The number of charged attempts in each row is controlled by its own
retry process, even after an adaptively chosen earlier query. -/
theorem safe_queries (hX : XofStreams e.X) (hc : ClearOk) (h : e.HashAssumptions)
    (read : e.Reader) (initial : Ω → State n) (q : ℕ) :
    prob (e.environments q) (e.validRun read initial)ᶜ ≤ (q : ℝ) * (2 : ℝ)^(-(1782 : ℝ)) := by
  unfold environments PathDist.experiment
  apply FullRegular.prob_bind_le
  intro ω _
  rw [FullRegular.prob_map]
  exact queries_fault (tapes (e.key ω) 0) (e.publicResult read ω) (e.retained read ω)
    (e.validTrial read ω) (by positivity) one_call_budget
    (e.per_trial_bound hX hc h read ω) (e.per_trial_retry hX hc h read ω)
    (e.stop ω) [] (initial ω) q []

end Experiment

namespace Public
variable (p : Public Ω n)

noncomputable def single (read : p.Reader) (ω : Ω) (obs : List Reply) :
    PMF (Option Reply) :=
  (rowDist (tapes (p.experiment.key ω) 0)).map (p.api read ω obs)

private theorem subset_on_support {α : Type} (μ : PMF α) (A B : Set α)
    (h : ∀ z ∈ μ.support, z ∈ A → z ∈ B) : prob μ A ≤ prob μ B := by
  rw [FullRegular.prob_congr_support μ A (A ∩ μ.support)
    (fun _ hz => ⟨fun ha => ⟨ha, hz⟩, And.left⟩)]
  exact TargetCoset.a6_prob_mono _ fun z hz => h z hz.2 hz.1

/-- The discrepancy can occur only on a row where some reached attempt
violates the simultaneous return contract for the Rust workspace. -/
theorem mismatch_le (hX : XofStreams p.X) (hc : ClearOk) (h : p.Assumptions)
    (read : p.Reader) (ω : Ω) (obs : List Reply) (s : State n) :
    prob (rowDist (tapes (p.experiment.key ω) 0)) {row |
      let x := executeWithExit (p.experiment.publicResult read ω obs)
        (p.experiment.retained read ω obs) 0 lastCounter s row
      p.api read ω obs row ≠ some (result x.1.2, x.1.1)} ≤ (2 : ℝ)^(-(1782 : ℝ)) := by
  refine (subset_on_support _ _ _ ?_).trans (p.experiment.safe_call hX hc h read ω obs s)
  intro row hr hne good
  exact hne (p.api_of_safe hX read ω obs s row (seqDist_length _ _ _ _ hr) good)

/-- Per-query signing success at any history. The actual public output is
used directly. No conditioning away execution errors is needed. -/
theorem proposition3 (hn : n = 512 ∨ n = 1024) (hX : XofStreams p.X) (hc : ClearOk)
    (h : p.Assumptions) (read : p.Reader) (ω : Ω) (obs : List Reply) :
    FullRetry.ApiSuccess n (p.single read ω obs) := by
  let e := p.experiment
  exact FullRetry.api_success_of_tv (e.returned ω) (e.paths ω) (e.paths_bound ω) e.X
    (e.M ω obs) (h.terminates ω obs) (h.one_query ω obs) (tapes (e.key ω) 0)
    (e.publicResult read ω obs) (e.retained read ω obs) (e.conditional_tv hX hc h read ω obs)
    (start n hn) (p.api read ω obs) (fun _ _ _ hex => by
      have hctr := WithSource.count_bound hex
      unfold lastCounter
      omega)
    (p.mismatch_le hX hc h read ω obs (start n hn))

/-- A bound for the union of all failed replies or an evaluation error.
This estimate uses the number of requested calls, not a cap on the sum
of retries. It also gives zero for the empty experiment. -/
theorem failure (hn : n = 512 ∨ n = 1024) (hX : XofStreams p.X) (hc : ClearOk)
    (h : p.Assumptions) (read : p.Reader) (q : ℕ) :
    prob (p.queries read q) (includeErrors {x | failedHistory x.2}) ≤
      (q : ℝ) * (1 / 2^868) := by
  let e := p.experiment
  let initial := fun _ : Ω => start n hn
  have hb := FullRetry.execution_failure_of_tv_slack e.coins e.returned e.paths e.paths_bound
    e.X e.M h.terminates h.one_query (fun ω => tapes (e.key ω) 0)
    (e.publicResult read) (e.retained read) initial e.stop (e.conditional_tv hX hc h read) q
  change prob (e.rustQueries read initial q) {x | failedHistory x.2} ≤ _ at hb
  rw [e.rustQueries_eq_run] at hb
  refine (lifted_event_le (e.environments q) (e.run read initial) (p.evaluate read)
    (e.validRun read initial) (p.evaluate_of_valid hX read initial q) {x | failedHistory x.2}).trans ?_
  refine (add_le_add hb (e.safe_queries hX hc h read initial q)).trans ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hlt : (2 : ℝ)^(-(1782 : ℝ)) ≤ 1 / 2^1700 := by
    rw [show 1 / (2 : ℝ)^(1700 : ℕ) = 2^(-(1700 : ℝ)) by
      rw [Real.rpow_neg (by norm_num), one_div]
      norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  exact (add_le_add le_rfl hlt).trans_eq (sub_add_cancel _ _)

theorem failure_window (hn : n = 512 ∨ n = 1024) (hX : XofStreams p.X) (hc : ClearOk)
    (h : p.Assumptions) (read : p.Reader) (q : ℕ) (hq : q ≤ 2^64) :
    prob (p.queries read q) (includeErrors {x | failedHistory x.2}) ≤ 1 / 2^804 := by
  refine (p.failure hn hX hc h read q).trans ?_
  have hb : (q : ℝ) ≤ (2 : ℝ) ^ (64 : ℕ) := by exact_mod_cast hq
  exact (mul_le_mul_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ 1 / 2^868)).trans
    (by rw [show (2 : ℝ)^868 = 2^64 * 2^804 by rw [← pow_add]]; field_simp; exact le_rfl)

end Public
end FalconQ64.Refine.FullRust
