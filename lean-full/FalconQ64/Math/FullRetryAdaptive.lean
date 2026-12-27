/-
A consequence of Proposition 3 for the experiment of Theorem 5. Charge
failures once per completed signing query, allowing an adaptive stopping
decision and state retained across calls. The attempt counter is reset
for each request.
-/
import FalconQ64.Math.FullRetry
import FalconQ64.Math.FullQueryCharge
import FalconQ64.Math.FullQueryExecution

set_option autoImplicit false
set_option exponentiation.threshold 1024

namespace FalconQ64.Math.FullRetry

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (saltAtt)
open FalconQ64.Refine
open FalconQ64.Math.FullQueryProcess
open FalconQ64.Math.FullRegular (prob_map prob_bind_le prob_congr_support)
open FalconQ64.Math.QueryHash (context Terminates)
open scoped ENNReal

variable {σ α β Ω : Type} {n : ℕ}

private theorem finite_mass (μ : PMF α) (E : Set α) : μ.toOuterMeasure E ≠ ∞ := by
  rw [PMF.toOuterMeasure_apply]
  exact μ.tsum_coe_indicator_ne_top _

/-- On the first event the entire conditional mass may be lost. Otherwise
only the given conditional probability needs to be added. -/
private theorem bind_with_exception (μ : PMF α) (κ : α → PMF β) (E : Set β) (A : Set α)
    (d : ℝ) (hd : 0 ≤ d) (h : ∀ x, x ∉ A → prob (κ x) E ≤ d) :
    prob (μ.bind κ) E ≤ prob μ A + d := by
  classical
  have he : (μ.bind κ).toOuterMeasure E ≤ μ.toOuterMeasure A + ENNReal.ofReal d := by
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
    calc
      _ ≤ ∑' x, (A.indicator (⇑μ) x + μ x * ENNReal.ofReal d) := by
        refine tsum_le_tsum fun x => ?_
        by_cases hx : x ∈ A
        · rw [Set.indicator_of_mem hx]
          have hle : (κ x).toOuterMeasure E ≤ 1 := by
            rw [PMF.toOuterMeasure_apply]
            exact (tsum_le_tsum fun i =>
              Set.indicator_le_self' (fun _ _ => zero_le) i).trans (PMF.tsum_coe _).le
          exact le_add_of_le_of_nonneg ((mul_le_mul_right hle _).trans_eq (mul_one _))
            (by positivity)
        · rw [Set.indicator_of_notMem hx, zero_add]
          have hu := ENNReal.ofReal_le_ofReal (h x hx)
          rw [prob, ENNReal.ofReal_toReal (finite_mass _ _)] at hu
          exact mul_le_mul_right hu _
      _ = _ := by rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hfin := ENNReal.add_ne_top.mpr ⟨finite_mass μ A, ENNReal.ofReal_ne_top (r := d)⟩
  have hm := ENNReal.toReal_mono hfin he
  rw [ENNReal.toReal_add (finite_mass _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hd] at hm
  exact hm

/-- In the public observation, failure is represented by a missing signature.
The exit state and the disclosed retry count are both unrestricted. -/
theorem missing_signature (step : ℕ → Transition σ) (s : σ)
    (h : PublicSuccess (publicTrace step s)) :
    prob (traceWithExit step 0 lastCounter s) {x | result x.1.2 = none} < 1 / 2^868 := by
  have he : prob (publicTrace step s) {x | result x.2 = none} =
      prob (publicTrace step s) {x | x.2 = .arithmeticFailure} := by
    apply prob_congr_support
    intro x hx
    rw [publicTrace, traceWithExit_fst_indexed] at hx
    have hn := checkedWithState_no_retry _ _ _ x hx
    cases ho : x.2 <;> simp [result, ho] at hn ⊢
  rw [publicTrace, prob_map] at he
  exact he.trans_lt h.failure

/-- At least one completed signing query returned failure. -/
def failedHistory (ys : List RustQueries.Reply) : Prop := ∃ y ∈ ys, y.1 = none

private theorem failedHistory_pure (obs : List RustQueries.Reply) (hh : ¬ failedHistory obs) :
    prob (PMF.pure obs) {ys | failedHistory ys} = 0 := by
  rw [prob, PMF.toOuterMeasure_pure_apply, ite_eq_right (by exact hh), ENNReal.toReal_zero]

/-- The union bound uses the number of additional signing queries q.
The adversary may stop before any one of them, even at the empty history. -/
theorem stopped_failure (b : Stateful σ) (stop : Stop)
    (h : ∀ obs s, PublicSuccess (publicTrace (b obs) s))
    (q : ℕ) (obs : List RustQueries.Reply) (s : σ) (hh : ¬ failedHistory obs) :
    prob (stoppedWithState b stop q obs s) {ys | failedHistory ys} ≤ q * (1 / 2^868) := by
  induction q generalizing obs s with
  | zero => simp [stoppedWithState, failedHistory_pure obs hh]
  | succ q ih =>
    rw [stoppedWithState]
    split
    · rw [failedHistory_pure obs hh]
      positivity
    · refine (bind_with_exception _ _ _ {x | result x.1.2 = none} (q * (1 / 2^868))
        (by positivity) ?_).trans ?_
      · intro x hx
        apply ih
        rintro ⟨y, hy, he⟩
        rcases List.mem_append.mp hy with hy | hy
        · exact hh ⟨y, hy, he⟩
        · obtain rfl := List.mem_singleton.mp hy
          exact hx he
      · refine (add_le_add (missing_signature _ _ (h obs s)).le le_rfl).trans_eq ?_
        push_cast
        ring

/-- Proposition 3, at every completed public history and retained private
state under the same attempt comparison used for Theorem 5. -/
theorem conditional_success (k : ForgeryBound.ReturnedKey n) (Q : Walk.Target → PMF (List ℤ))
    (hQ : SamplerComparison k Q) (X : List ℕ → ℕ → ℕ) (M : List RustQueries.Reply → List ℕ)
    (ht : ∀ obs, Terminates k X (M obs)) (hp : ∀ obs, OneQueryBound k Q X (M obs))
    (b : Stateful σ)
    (htv : ConditionalTV (fun obs => saltAtt (attempt k Q) (context k X (M obs))) b
      ((2:ℝ)^(-(1783:ℝ)))) (obs : List RustQueries.Reply) (s : σ) :
    PublicSuccess (publicTrace (b obs) s) :=
  public_success_of_tv k Q hQ X _ (ht obs) (hp obs) _ (htv obs) s

/-- Fixed-point failure across actual, adaptively stopped, deterministic
executions of a program supplied with independent tapes. -/
theorem execution_failure_of_tv (μ : PMF Ω) (key : Ω → ForgeryBound.ReturnedKey n)
    (Q : Ω → Walk.Target → PMF (List ℤ)) (hQ : ∀ ω, SamplerComparison (key ω) (Q ω))
    (X : List ℕ → ℕ → ℕ) (M : Ω → List RustQueries.Reply → List ℕ)
    (ht : ∀ ω obs, Terminates (key ω) X (M ω obs))
    (hp : ∀ ω obs, OneQueryBound (key ω) (Q ω) X (M ω obs))
    (tape : Ω → PMF α) (observe : Ω → Observe σ α) (next : Ω → Update σ α)
    (start : Ω → σ) (stop : Ω → Stop)
    (htv : ∀ ω, ConditionalTV (fun obs =>
      saltAtt (attempt (key ω) (Q ω)) (context (key ω) X (M ω obs)))
      (queryStep (tape ω) (observe ω) (next ω)) ((2:ℝ)^(-(1783:ℝ)))) (q : ℕ) :
    prob (execution μ tape observe next start stop q) {x | failedHistory x.2} ≤
      q * (1 / 2^868) := by
  rw [execution_eq, stoppedCallsWithState, experiment]
  apply prob_bind_le
  intro ω _
  rw [prob_map]
  exact stopped_failure _ (stop ω)
    (conditional_success (key ω) (Q ω) (hQ ω) X (M ω) (ht ω) (hp ω) _ (htv ω))
    q [] (start ω) (by simp [failedHistory])

theorem query_failure_limit (q : ℕ) (hq : q ≤ SigningQueries.queryLimit) :
    (q : ℝ) * (1 / 2^868) ≤ 1 / 2^804 := by
  have h : (q : ℝ) ≤ 2^64 := by
    unfold SigningQueries.queryLimit at hq
    exact_mod_cast hq
  exact (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 1 / 2^868)).trans_eq
    (by norm_num)

end FalconQ64.Math.FullRetry
