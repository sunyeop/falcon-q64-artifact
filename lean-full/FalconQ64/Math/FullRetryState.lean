/-
A checked call may retain private implementation state on retries. This
covers readers and work buffers that depend on the attempt index or on
discarded attempt data. Only the marginal conditional bounds are needed.
-/
import FalconQ64.Math.FullRetryCall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace FalconQ64.Math.FullRetry

open FalconQ64.Spec.PathDist
open FalconQ64.Spec.Output (CandidateOutcome)
open scoped ENNReal

variable {σ : Type}

/-- Draw an outcome and the private state for the next attempt. -/
abbrev Transition (σ : Type) := σ → PMF (CandidateOutcome × σ)

/-- The observable marginal of the next attempt, before the counter test. -/
noncomputable def marginal (step : Transition σ) (s : σ) : PMF CandidateOutcome :=
  (step s).map Prod.fst

/-- A non-retry returns immediately. Only the retry branch uses the next state. -/
noncomputable def advanceWithState (μ : PMF (CandidateOutcome × σ)) (ν : σ → PMF Reply) :
    PMF Reply :=
  μ.bind fun x => if x.1 = .retry then (ν x.2).map increment else PMF.pure (0,x.1)

noncomputable def checkedWithState (step : Transition σ) : ℕ → σ → PMF Reply
  | 0, _ => PMF.pure (0,.arithmeticFailure)
  | j+1, s => advanceWithState (step s) (checkedWithState step j)

/-- When the marginal attempt law does not depend on private state this
agrees exactly with the independent checked-call law. -/
theorem checkedWithState_eq (step : Transition σ) (μ : PMF CandidateOutcome)
    (he : ∀ s, marginal step s = μ) (j : ℕ) (s : σ) :
    checkedWithState step j s = checkedTrace μ j := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    rw [checkedWithState, checkedTrace, advanceWithState, advance]
    simp only [ih]
    have hs : (step s).map Prod.fst = μ := he s
    conv => rhs; lhs; rw [← hs]
    rw [PMF.bind_map]
    rfl

theorem checkedWithState_no_retry (step : Transition σ) (j : ℕ) (s : σ)
    (x : Reply) (hx : x ∈ (checkedWithState step j s).support) : x.2 ≠ .retry := by
  induction j generalizing s x with
  | zero => simp [checkedWithState] at hx; simp [hx]
  | succ j ih =>
    rw [checkedWithState, advanceWithState, PMF.mem_support_bind_iff] at hx
    obtain ⟨a, _, hx⟩ := hx
    by_cases ha : a.1 = .retry
    · rw [ite_eq_left ha, PMF.support_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ih a.2 y hy
    · rw [ite_eq_right ha, PMF.support_pure, Set.mem_singleton_iff] at hx
      exact hx ▸ ha

private theorem event_finite {α : Type} (μ : PMF α) (A : Set α) :
    μ.toOuterMeasure A ≠ ∞ := by
  rw [PMF.toOuterMeasure_apply]
  exact μ.tsum_coe_indicator_ne_top _

/-- A uniform bound on an event after a retry suffices even when the next
state depends on the entire discarded attempt. -/
theorem advanceWithState_event (μ : PMF (CandidateOutcome × σ)) (ν : σ → PMF Reply)
    (E : Set Reply) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ s, prob (ν s) (increment ⁻¹' E) ≤ b) :
    prob (advanceWithState μ ν) E ≤
      prob (μ.map Prod.fst) {o | (0,o) ∈ E} + prob (μ.map Prod.fst) {.retry} * b := by
  classical
  let A : Set CandidateOutcome := {o | (0,o) ∈ E}
  let R : Set CandidateOutcome := {.retry}
  have hmain : (advanceWithState μ ν).toOuterMeasure E ≤
      (μ.map Prod.fst).toOuterMeasure A +
      (μ.map Prod.fst).toOuterMeasure R * ENNReal.ofReal b := by
    rw [advanceWithState, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
      ← ENNReal.tsum_mul_right, ← tsum_add]
    refine tsum_le_tsum fun x => ?_
    by_cases hx : x.1 = .retry
    · rw [ite_eq_left hx, PMF.toOuterMeasure_map_apply,
        Set.indicator_of_mem (show x ∈ Prod.fst ⁻¹' R from hx)]
      have hb' := ENNReal.ofReal_le_ofReal (h x.2)
      rw [prob, ENNReal.ofReal_toReal (event_finite _ _)] at hb'
      exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_right hb' _)
    · rw [ite_eq_right hx, PMF.toOuterMeasure_pure_apply]
      by_cases hmem : (0,x.1) ∈ E
      · rw [ite_eq_left hmem, mul_one, Set.indicator_of_mem (show x ∈ Prod.fst ⁻¹' A from hmem)]
        exact le_add_of_nonneg_right (by positivity)
      · simp [hmem]
  have hfin := ENNReal.mul_ne_top (event_finite (μ.map Prod.fst) R) (ENNReal.ofReal_ne_top (r := b))
  have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨event_finite _ _, hfin⟩) hmain
  rw [ENNReal.toReal_add (event_finite _ _) hfin, ENNReal.toReal_mul, ENNReal.toReal_ofReal hb] at ht
  exact ht

/-- Conditional retry bounds imply the geometric tail at every initial state. -/
theorem checkedWithState_tail (step : Transition σ) {p : ℝ} (hp : 0 ≤ p)
    (hr : ∀ s, prob (marginal step s) {.retry} ≤ p) (j : ℕ) (s : σ) (k : ℕ) :
    reach (checkedWithState step j s) k ≤ p^k := by
  induction j generalizing s k with
  | zero =>
    cases k with
    | zero => rw [reach_zero, pow_zero]
    | succ k =>
      rw [checkedWithState, reach, prob, PMF.toOuterMeasure_pure_apply, ite_eq_right
        (by simp), ENNReal.toReal_zero]
      exact pow_nonneg hp _
  | succ j ih =>
    cases k with
    | zero => rw [reach_zero, pow_zero]
    | succ k =>
      let E : Set Reply := {x | k+1 ≤ x.1}
      have he : increment ⁻¹' E = {x | k ≤ x.1} := by ext x; simp [E, increment]
      have hx := advanceWithState_event (step s) (checkedWithState step j) E (p^k)
        (pow_nonneg hp _) (fun t => by rw [he]; exact ih t k)
      have hempty : {o : CandidateOutcome | (0,o) ∈ E} = ∅ := by ext; simp [E]
      rw [hempty, show prob ((step s).map Prod.fst) ∅ = 0 by simp [prob], zero_add] at hx
      rw [pow_succ']
      exact hx.trans (mul_le_mul_of_nonneg_right (hr s) (pow_nonneg hp _))

/-- The true mean number of attempts, including a final checked failure. -/
theorem checkedWithState_mean (step : Transition σ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p < 1)
    (hr : ∀ s, prob (marginal step s) {.retry} ≤ p) (j : ℕ) (s : σ) :
    Summable (fun x => dens (checkedWithState step j s) x * ((x.1 : ℝ) + 1)) ∧
    meanAttempts (checkedWithState step j s) ≤ 1 / (1 - p) := by
  have he := checkedWithState_tail step hp hr j s
  have hg := summable_geometric_of_lt_one hp hp1
  have hs := Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) he hg
  obtain ⟨hf, hmean⟩ := meanAttempts_eq_sum _ hs
  refine ⟨hf, hmean.trans_le ((hs.tsum_le_tsum he hg).trans_eq ?_)⟩
  rw [tsum_geometric_of_lt_one hp hp1, one_div]

/-- A uniform conditional arithmetic bound q is paid only at reached
attempts. The p^j term charges the checked final value. -/
theorem checkedWithState_failure (step : Transition σ) {p q : ℝ} (hp : 0 ≤ p) (hp1 : p < 1)
    (hq : 0 ≤ q) (hr : ∀ s, prob (marginal step s) {.retry} ≤ p)
    (ha : ∀ s, prob (marginal step s) {.arithmeticFailure} ≤ q)
    (j : ℕ) (s : σ) :
    prob (checkedWithState step j s) {x | x.2 = .arithmeticFailure} ≤ q / (1-p) + p^j := by
  have hden : 0 < 1 - p := by linarith
  have hf : 0 ≤ q / (1-p) := div_nonneg hq hden.le
  induction j generalizing s with
  | zero =>
    rw [checkedWithState, prob, PMF.toOuterMeasure_pure_apply, ite_eq_left (by simp),
      ENNReal.toReal_one, pow_zero]
    linarith
  | succ j ih =>
    let E : Set Reply := {x | x.2 = .arithmeticFailure}
    have hb : 0 ≤ q / (1-p) + p^j := add_nonneg hf (pow_nonneg hp _)
    have hx := advanceWithState_event (step s) (checkedWithState step j) E _ hb ih
    calc
      _ ≤ q + p * (q / (1-p) + p^j) :=
        hx.trans (add_le_add (ha s) (mul_le_mul_of_nonneg_right (hr s) hb))
      _ = q / (1-p) + p^(j+1) := by
        rw [pow_succ']
        linarith only [div_mul_cancel₀ q hden.ne']

end FalconQ64.Math.FullRetry
