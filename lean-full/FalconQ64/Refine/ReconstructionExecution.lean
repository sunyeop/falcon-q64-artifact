/-
Specialize the existing finite-execution estimate to the sharper
coordinate-only bound. This changes neither the stopping rule nor the
allowance used by Theorem 5. The ordinary integer-coupling exception
and a properly reported signing failure are separate events.
-/
import FalconQ64.Refine.ReconstructionError
import FalconQ64.Refine.FullRustSafety

set_option autoImplicit false

namespace FalconQ64.Refine.ReconstructionExecution

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk)
open FalconQ64.Math FalconQ64.Math.FullQueryProcess
open FalconQ64.Math.ReconstructionError (exponent)
open FalconQ64.Refine.FullRust

variable {Ω : Type} {n : ℕ}

/-- All reached attempts, including the final counter position if it is
reached. The order of the quantifiers also covers buffer reuse. -/
theorem reached_error (e : Experiment Ω n) (hX : XofStreams e.X) (hc : ClearOk)
    (h : e.HashAssumptions) (read : e.Reader) (initial : Ω → State n) (q : ℕ) :
    prob (e.environments q) (e.validRun read initial)ᶜ ≤
      (q : ℝ) * (5000/4989 * (2 : ℝ)^(-exponent n)) := by
  let δ := (2 : ℝ)^(-exponent n)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hfix : δ + 11/5000 * (5000/4989 * δ) ≤ 5000/4989 * δ := by
    apply le_of_eq
    ring
  unfold Experiment.environments experiment
  apply FullRegular.prob_bind_le
  intro ω _
  rw [FullRegular.prob_map]
  refine queries_fault (tapes (e.key ω) 0) (e.publicResult read ω) (e.retained read ω)
    (e.validTrial read ω) (by positivity) hfix ?_ ?_ (e.stop ω) [] (initial ω) q []
  · intro obs _ _
    exact ReconstructionError.rawTrial_uniform_error (e.key ω) e.X hX hc (e.ask ω obs)
      e.domain (h.terminates ω obs) read.get (read.delivers ω)
  · intro obs _ s
    have hs := (e.proposition3 hX hc h read ω obs s).first.le.trans (FullRetry.firstLimit_le n)
    have hb := (QueryRetry.retry_le_noSignature _).trans hs
    unfold Experiment.steps trial at hb
    rw [FullRetry.tapeStep_marginal, FullRegular.prob_map] at hb
    exact hb

/-- The exact geometric multiplier costs less than 1/100 bit. -/
theorem multiplier_le : (5000 : ℝ)/4989 ≤ 2 ^ (1/100 : ℝ) := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  refine le_trans ?_ (Real.add_one_le_exp _)
  linarith only [Real.log_two_gt_d9]

/-- Up to 2^64 signing queries the exponents are 81461.99 for n = 512
and 39405.99 for n = 1024. Only evaluation errors count here. Arithmetic-failure
returns and rejections remain ordinary observed outcomes. -/
theorem execution_error (e : Experiment Ω n) (hX : XofStreams e.X) (hc : ClearOk)
    (h : e.HashAssumptions) (read : e.Reader) (initial : Ω → State n)
    (q : ℕ) (hq : q ≤ 2^64) :
    prob (e.environments q) (e.validRun read initial)ᶜ ≤
      (2 : ℝ)^(-(if n = 512 then 8146199/100 else 3940599/100 : ℝ)) := by
  have hq' : (q : ℝ) ≤ (2 : ℝ) ^ (64 : ℕ) := by exact_mod_cast hq
  refine (reached_error e hX hc h read initial q).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul hq' multiplier_le (by norm_num) (by positivity)) (by positivity)).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  refine le_of_eq (congrArg (fun x : ℝ => (2 : ℝ) ^ x) ?_)
  unfold exponent
  split <;> norm_num

open FalconQ64.Refine.RustQueries (Reply)

/-- Mark an error exactly when a reached request uses an input outside
the checked domain. Unread entries of the experiment are ignored. -/
def reachedOverflow (e : Experiment Ω n) (read : e.Reader) (initial : Ω → State n) :
    Set (Ω × List (List (List ℕ))) :=
  {x | ¬ queriesSafe (e.publicResult read x.1) (e.retained read x.1)
    (fun obs _ _ z => z ∉ ReconstructionError.overflow (e.key x.1) e.X
      ((e.ask x.1 obs).input (e.key x.1).mathKey.t e.domain))
    (e.stop x.1) [] (initial x.1) x.2}

private theorem supported_entry {α : Type} (p : PMF α) (m : ℕ) (xs : List α)
    (h : xs ∈ (seqDist (fun _ => p) m []).support) (x : α) (hx : x ∈ xs) :
    x ∈ p.support := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  exact seqDist_supported (fun _ => p) m [] xs h i hi

private theorem rows_congr {α σ : Type} (p : PMF α) (obs : Observe σ α) (update : Update σ α)
    (A B : SafeStep σ α) (stop : Stop)
    (he : ∀ hist r s z, z ∈ p.support → (A hist r s z ↔ B hist r s z))
    (hist : List Reply) (s : σ) (rows : List (List α))
    (hr : ∀ row ∈ rows, ∀ z ∈ row, z ∈ p.support) :
    queriesSafe obs update A stop hist s rows ↔ queriesSafe obs update B stop hist s rows := by
  have row_eq (hist : List Reply) (r : ℕ) (s : σ) (row : List α)
      (hs : ∀ z ∈ row, z ∈ p.support) :
      callSafe obs update A hist r s row ↔ callSafe obs update B hist r s row := by
    induction row generalizing s r with
    | nil => rfl
    | cons z rest ih =>
      rw [callSafe, callSafe, he _ _ _ z (hs z List.mem_cons_self),
        ih _ _ (fun u hu => hs u (List.mem_cons_of_mem _ hu))]
  induction rows generalizing hist s with
  | nil => rfl
  | cons row tail ih =>
    rw [queriesSafe, queriesSafe]
    apply imp_congr_right
    intro _
    apply and_congr
    · exact row_eq _ _ _ _ (hr row List.mem_cons_self)
    · exact ih _ _ (fun u hu => hr u (List.mem_cons_of_mem _ hu))

/-- The two events agree pointwise on the support of all experiments.
No event with an incorrect returned word survives the overflow test. -/
theorem reachedOverflow_iff (e : Experiment Ω n) (hX : XofStreams e.X) (hc : ClearOk)
    (h : e.HashAssumptions) (read : e.Reader) (initial : Ω → State n) (q : ℕ)
    (x : Ω × List (List (List ℕ))) (hx : x ∈ (e.environments q).support) :
    x ∈ reachedOverflow e read initial ↔ x ∉ e.validRun read initial := by
  unfold Experiment.environments experiment at hx
  rw [PMF.support_bind] at hx
  obtain ⟨ω, _, hx⟩ := Set.mem_iUnion₂.mp hx
  rw [PMF.support_map] at hx
  obtain ⟨rows, hrows, rfl⟩ := hx
  apply not_congr
  refine rows_congr (tapes (e.key ω) 0) (e.publicResult read ω) (e.retained read ω)
    _ (e.validTrial read ω) _ ?_ _ _ rows ?_
  · intro hist r s z hz
    have hr := read.delivers ω z hz
    have ha := h.terminates ω hist
    have hi (t : State n) := ReconstructionError.rawTrial_overflow_iff (e.key ω)
      e.X hX hc (e.ask ω hist) e.domain ha t z hz _ hr
    have he (t : State n) := ReconstructionError.rawTrial_error_iff (e.key ω)
      e.X hX hc (e.ask ω hist) e.domain ha t z hz _ hr
    constructor
    · exact fun hgood t => not_not.mp (mt ((he t).trans (hi t)).mp hgood)
    · intro hgood hover
      let t := start n (e.key ω).mathKey.setup.key.deg
      exact (he t).mpr ((hi t).mpr hover) (hgood t)
  · intro row hrow
    have := supported_entry (seqDist (fun _ => tapes (e.key ω) 0) (lastCounter+1) [])
      q rows hrows row hrow
    exact supported_entry _ _ row this

theorem reachedOverflow_probability (e : Experiment Ω n) (hX : XofStreams e.X) (hc : ClearOk)
    (h : e.HashAssumptions) (read : e.Reader) (initial : Ω → State n)
    (q : ℕ) (hq : q ≤ 2^64) :
    prob (e.environments q) (reachedOverflow e read initial) =
      prob (e.environments q) (e.validRun read initial)ᶜ ∧
    prob (e.environments q) (reachedOverflow e read initial) ≤
      (2 : ℝ)^(-(if n = 512 then 8146199/100 else 3940599/100 : ℝ)) := by
  have he := FullRegular.prob_congr_support (e.environments q)
    (reachedOverflow e read initial) (e.validRun read initial)ᶜ
    (reachedOverflow_iff e hX hc h read initial q)
  exact ⟨he, he.trans_le (execution_error e hX hc h read initial q hq)⟩

end FalconQ64.Refine.ReconstructionExecution
