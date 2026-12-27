/-
Exact laws of a completed signing call, recording the number of retries.
The unrestricted call terminates when the first non-retry occurs. The
checked call forces failure on the final counter value. Both use an
independent draw from the same fixed request law for every attempt.
-/
import FalconQ64.Spec.PathDist
import FalconQ64.Spec.Output
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false

namespace FalconQ64.Math.FullRetry

open FalconQ64.Spec.PathDist
open FalconQ64.Spec.Output (CandidateOutcome)
open scoped ENNReal

/-- First component is J−1, the number of retries reported at completion. -/
abbrev Reply := ℕ × CandidateOutcome

def increment (x : Reply) : Reply := (x.1+1, x.2)

/-- Prepend an independent attempt at the same request. -/
noncomputable def advance (μ : PMF CandidateOutcome) (ν : PMF Reply) : PMF Reply :=
  μ.bind fun o => if o = .retry then ν.map increment else PMF.pure (0,o)

/-- The finite counter admits j ordinary attempts and a last forced failure.
For Rust, j is 2^64−1 initially. -/
noncomputable def checkedTrace (μ : PMF CandidateOutcome) : ℕ → PMF Reply
  | 0 => PMF.pure (0,.arithmeticFailure)
  | j+1 => advance μ (checkedTrace μ j)

/-- Probability of a particular non-retry response at the current attempt. -/
noncomputable def responseMass (μ : PMF CandidateOutcome) (o : CandidateOutcome) : ℝ≥0∞ :=
  if o = .retry then 0 else μ o

variable (μ : PMF CandidateOutcome)

theorem responseMass_sum : ∑' o, responseMass μ o = 1 - μ .retry := by
  classical
  apply ENNReal.eq_sub_of_add_eq (μ.apply_ne_top _)
  rw [add_comm, ← PMF.tsum_coe μ, tsum_eq_add_tsum_ite CandidateOutcome.retry (f := ⇑μ)]
  congr 1
  refine tsum_congr fun o => ?_
  by_cases ho : o = .retry <;> simp [responseMass, ho]

private theorem retry_lt (hr : prob μ {.retry} < 1) : μ .retry < 1 := by
  rw [prob, PMF.toOuterMeasure_apply_singleton] at hr
  exact (ENNReal.toReal_lt_toReal (μ.apply_ne_top _) ENNReal.one_ne_top).mp (by simpa using hr)

/-- The mass of (j,o) is the product of j independent retry probabilities
and one final outcome probability. These masses sum to one. -/
noncomputable def ordinaryTrace (hr : prob μ {.retry} < 1) : PMF Reply :=
  ⟨fun x => (μ .retry)^x.1 * responseMass μ x.2, by
    apply CompleteLattice.summable.hasSum_iff.mpr
    rw [tsum_prod (f := fun (j : ℕ) (o : CandidateOutcome) => μ .retry ^ j * responseMass μ o)]
    simp only [ENNReal.tsum_mul_left, responseMass_sum, ENNReal.tsum_mul_right,
      ENNReal.tsum_geometric]
    exact ENNReal.inv_mul_cancel (tsub_pos_of_lt (retry_lt μ hr)).ne'
      (ENNReal.sub_ne_top ENNReal.one_ne_top)⟩

theorem ordinaryTrace_apply (hr : prob μ {.retry} < 1) (j : ℕ) (o : CandidateOutcome) :
    ordinaryTrace μ hr (j,o) = (μ .retry)^j * responseMass μ o := rfl

private theorem shift_zero (ν : PMF Reply) (o : CandidateOutcome) :
    ν.map increment (0,o) = 0 := by
  rw [PMF.map_apply]
  simp [increment]

private theorem shift_succ (ν : PMF Reply) (j : ℕ) (o : CandidateOutcome) :
    ν.map increment (j+1,o) = ν (j,o) := by
  rw [PMF.map_apply, tsum_eq_single (j,o)]
  · simp [increment]
  · rintro ⟨i,p⟩ h
    rw [ite_eq_right]
    simp only [increment, Prod.mk.injEq, Nat.succ.injEq]
    exact fun e => h (Prod.ext e.1.symm e.2.symm)

theorem advance_zero (ν : PMF Reply) (o : CandidateOutcome) :
    advance μ ν (0,o) = responseMass μ o := by
  rw [advance, PMF.bind_apply, tsum_eq_single o]
  · by_cases ho : o = .retry
    · rw [ite_eq_left ho, shift_zero, mul_zero, responseMass, ite_eq_left ho]
    · simp [ho, responseMass]
  · intro p hp
    by_cases hr : p = .retry
    · rw [ite_eq_left hr, shift_zero, mul_zero]
    · simp [hr, PMF.pure_apply, Ne.symm hp]

theorem advance_succ (ν : PMF Reply) (j : ℕ) (o : CandidateOutcome) :
    advance μ ν (j+1,o) = μ .retry * ν (j,o) := by
  rw [advance, PMF.bind_apply, tsum_eq_single CandidateOutcome.retry]
  · rw [ite_eq_left rfl, shift_succ]
  · intro p hp
    simp [hp, PMF.pure_apply]

/-- The closed-form unrestricted call obeys the independent-attempt recursion. -/
theorem ordinaryTrace_unfold (hr : prob μ {.retry} < 1) :
    ordinaryTrace μ hr = advance μ (ordinaryTrace μ hr) := by
  ext ⟨j,o⟩
  cases j with
  | zero => rw [advance_zero, ordinaryTrace_apply, pow_zero, one_mul]
  | succ j => rw [advance_succ, ordinaryTrace_apply, ordinaryTrace_apply, pow_succ', mul_assoc]

/-- An actual checked call is the unrestricted one censored at its counter
limit. Equality at the limit forces failure even for a successful candidate. -/
def censor (j : ℕ) (x : Reply) : Reply :=
  if x.1 < j then x else (j,.arithmeticFailure)

theorem checkedTrace_eq_censor (hr : prob μ {.retry} < 1) (j : ℕ) :
    checkedTrace μ j = (ordinaryTrace μ hr).map (censor j) := by
  induction j with
  | zero =>
    have hc : censor 0 = Function.const Reply (0,CandidateOutcome.arithmeticFailure) := by
      funext x
      simp [censor]
    rw [checkedTrace, hc, PMF.map_const]
  | succ j ih =>
    rw [checkedTrace, ih]
    conv => rhs; rw [ordinaryTrace_unfold μ hr, advance, PMF.map_bind]
    unfold advance
    congr 1
    funext o
    by_cases ho : o = .retry
    · rw [ite_eq_left ho, ite_eq_left ho, PMF.map_comp, PMF.map_comp]
      congr 1
      funext x
      simp [Function.comp, increment, censor]
      split <;> rfl
    · simp [ho, PMF.pure_map, censor]

/-- Survival after k attempts, equivalently J > k. -/
noncomputable def reach (ν : PMF Reply) (k : ℕ) : ℝ :=
  prob ν {x | k ≤ x.1}

theorem reach_zero (ν : PMF Reply) : reach ν 0 = 1 := by
  have e : ν.toOuterMeasure {x | 0 ≤ x.1} = 1 :=
    (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (fun _ _ => Nat.zero_le _)
  rw [reach, prob, e, ENNReal.toReal_one]

theorem reach_advance (ν : PMF Reply) (k : ℕ) :
    reach (advance μ ν) (k+1) = prob μ {.retry} * reach ν k := by
  rw [reach, advance, prob, PMF.toOuterMeasure_bind_apply, tsum_eq_single CandidateOutcome.retry]
  · have he : increment ⁻¹' {x : Reply | k+1 ≤ x.1} = {x | k ≤ x.1} := by
      ext x
      simp [increment]
    rw [ite_eq_left rfl, PMF.toOuterMeasure_map_apply, he, ENNReal.toReal_mul,
      prob, PMF.toOuterMeasure_apply_singleton]
    rfl
  · intro o ho
    simp [ho, PMF.toOuterMeasure_pure_apply]

theorem ordinaryTrace_reach (hr : prob μ {.retry} < 1) (k : ℕ) :
    reach (ordinaryTrace μ hr) k = prob μ {.retry} ^ k := by
  induction k with
  | zero => rw [reach_zero, pow_zero]
  | succ k ih =>
    rw [ordinaryTrace_unfold μ hr, reach_advance, ih, pow_succ']

theorem checkedTrace_reach (hr : prob μ {.retry} < 1) (j k : ℕ) :
    reach (checkedTrace μ j) k = if k ≤ j then prob μ {.retry} ^ k else 0 := by
  rw [checkedTrace_eq_censor μ hr, reach, prob, PMF.toOuterMeasure_map_apply]
  by_cases hk : k ≤ j
  · have he : censor j ⁻¹' {x : Reply | k ≤ x.1} = {x | k ≤ x.1} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, censor]
      split <;> omega
    rw [he, ite_eq_left hk]
    exact ordinaryTrace_reach μ hr k
  · have he : censor j ⁻¹' {x : Reply | k ≤ x.1} = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, censor, Set.notMem_empty, iff_false]
      split <;> omega
    simp [he, hk]

/-- In the absence of range failures, the unrestricted call produces a
signature with total probability one. -/
theorem ordinaryTrace_accept (hr : prob μ {.retry} < 1)
    (hf : prob μ {.arithmeticFailure} = 0) :
    prob (ordinaryTrace μ hr) {x | ∃ sig, x.2 = .accept sig} = 1 := by
  rw [prob, PMF.toOuterMeasure_apply_singleton, ENNReal.toReal_eq_zero_iff] at hf
  have ha := hf.resolve_right (μ.apply_ne_top _)
  suffices (ordinaryTrace μ hr).toOuterMeasure {x | ∃ sig, x.2 = .accept sig} = 1 by
    rw [prob, this, ENNReal.toReal_one]
  apply (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr
  rintro ⟨j,o⟩ ho
  rw [PMF.mem_support_iff, ordinaryTrace_apply] at ho
  cases o <;> simp_all [responseMass]

/-- Expected number of attempts. The summand counts the final attempt,
including forced failure when the checked counter is exhausted. -/
noncomputable def meanAttempts (ν : PMF Reply) : ℝ :=
  ∑' x, dens ν x * ((x.1 : ℝ) + 1)

private theorem sum_tail_ennreal (ν : PMF Reply) :
    (∑' x, ν x * ((x.1 : ℝ≥0∞) + 1)) = ∑' k : ℕ, ν.toOuterMeasure {x | k ≤ x.1} := by
  simp only [PMF.toOuterMeasure_apply]
  rw [tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_eq_sum (s := Finset.range (x.1+1))]
  · have he : ∀ k ∈ Finset.range (x.1+1), {z : Reply | k ≤ z.1}.indicator ν x = ν x := by
      intro k hk
      exact Set.indicator_of_mem (show k ≤ x.1 from Nat.le_of_lt_succ (Finset.mem_range.mp hk)) _
    rw [Finset.sum_congr rfl he, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    rw [mul_comm]
  · intro k hk
    simp only [Finset.mem_range] at hk
    exact Set.indicator_of_notMem (show ¬ k ≤ x.1 by omega) _

/-- Convert between expectation and the tail sum, including summability
so a divergent real tsum cannot make the expected value zero. -/
theorem meanAttempts_eq_sum (ν : PMF Reply) (hs : Summable (reach ν)) :
    Summable (fun x => dens ν x * ((x.1 : ℝ) + 1)) ∧
    meanAttempts ν = ∑' k, reach ν k := by
  have hne (k : ℕ) : ν.toOuterMeasure {x | k ≤ x.1} ≠ ∞ := by
    rw [PMF.toOuterMeasure_apply]
    exact ν.tsum_coe_indicator_ne_top _
  have hsum : ∑' x, ν x * ((x.1 : ℝ≥0∞) + 1) ≠ ∞ := by
    rw [sum_tail_ennreal]
    have he := ENNReal.ofReal_tsum_of_nonneg (fun k => show 0 ≤ reach ν k from ENNReal.toReal_nonneg) hs
    simp only [reach, prob, ENNReal.ofReal_toReal (hne _)] at he
    rw [← he]
    exact ENNReal.ofReal_ne_top
  constructor
  · simpa only [dens, ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.natCast_ne_top _)
      ENNReal.one_ne_top, ENNReal.toReal_natCast, ENNReal.toReal_one] using
      ENNReal.summable_toReal hsum
  · have he := congrArg ENNReal.toReal (sum_tail_ennreal ν)
    rw [ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hsum), ENNReal.tsum_toReal_eq hne] at he
    simpa only [meanAttempts, reach, prob, dens, ENNReal.toReal_mul, ENNReal.toReal_add
      (ENNReal.natCast_ne_top _) ENNReal.one_ne_top, ENNReal.toReal_natCast, ENNReal.toReal_one] using he

end FalconQ64.Math.FullRetry
