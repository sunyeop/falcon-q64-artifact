/-
A checked signing call as a deterministic operation on tapes. Output and
private state come from the same tape. We sample all potential tapes in
advance and prove that unused suffixes have no effect on the result.
-/
import FalconQ64.Math.FullRetryState
import FalconQ64.Math.QueryReplies

set_option autoImplicit false

namespace FalconQ64.Math.FullRetry

open FalconQ64.Spec.PathDist
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Refine.RustQueries (replies replies_append_call)

variable {σ α : Type}

/-- A fresh tape generates both the observed outcome and the private state.
The same tape may influence both. -/
noncomputable def tapeStep (tape : PMF α) (observe : σ → α → CandidateOutcome)
    (next : σ → α → σ) : Transition σ :=
  fun s => tape.map fun z => (observe s z, next s z)

theorem tapeStep_marginal (tape : PMF α) (observe : σ → α → CandidateOutcome)
    (next : σ → α → σ) (s : σ) :
    marginal (tapeStep tape observe next) s = tape.map (observe s) := by
  rw [marginal, tapeStep, PMF.map_comp]
  rfl

variable (observe : σ → α → CandidateOutcome) (next : σ → α → σ)

/-- Run on a list of potential attempt tapes. A zero remaining counter
means the last attempt always fails, regardless of its outcome. The
empty-list branch is unreachable on supported lists of sufficient length. -/
def executeChecked : ℕ → σ → List α → Reply
  | 0, _, _ => (0, .arithmeticFailure)
  | _+1, _, [] => (0, .arithmeticFailure)
  | j+1, s, z :: zs =>
    if observe s z = .retry then increment (executeChecked j (next s z) zs)
    else (0, observe s z)

/-- A completed observation records at most j retries. The only possible
outcome at the last counter value is failure. -/
theorem executeChecked_bound (j : ℕ) (s : σ) (zs : List α) :
    let x := executeChecked observe next j s zs
    x.1 ≤ j ∧ x.2 ≠ .retry ∧ (x.1 = j → x.2 = .arithmeticFailure) := by
  induction j generalizing s zs with
  | zero => simp [executeChecked]
  | succ j ih =>
    cases zs with
    | nil => simp [executeChecked]
    | cons z zs =>
      by_cases h : observe s z = .retry
      · simpa [executeChecked, h, increment] using ih (next s z) zs
      · simp [executeChecked, h]

/-- The next request sees exactly one reply and this call's retry count.
Earlier completed calls are unaffected. -/
theorem executeChecked_replies (j : ℕ) (s : σ) (zs : List α)
    (hist : List CandidateOutcome)
    (boundary : hist = [] ∨ ∃ xs o, hist = xs ++ [o] ∧ o ≠ .retry) :
    let x := executeChecked observe next j s zs
    ∃ result : Option (List ℕ),
      replies ((hist ++ List.replicate x.1 .retry) ++ [x.2]) =
        replies hist ++ [(result, x.1)] := by
  have hn := (executeChecked_bound observe next j s zs).2.1
  dsimp only
  cases h : (executeChecked observe next j s zs).2 with
  | retry => exact False.elim (hn h)
  | arithmeticFailure => exact ⟨none, replies_append_call hist boundary _ none⟩
  | accept sig => exact ⟨some sig, replies_append_call hist boundary _ (some sig)⟩

/-- Tapes after the disclosed number of attempts are irrelevant. -/
theorem executeChecked_suffix (j : ℕ) (s : σ) (zs extra : List α)
    (hlen : (executeChecked observe next j s zs).1 < zs.length) :
    executeChecked observe next j s (zs ++ extra) = executeChecked observe next j s zs := by
  induction j generalizing s zs with
  | zero => rfl
  | succ j ih =>
    cases zs with
    | nil => simp at hlen
    | cons z zs =>
      by_cases h : observe s z = .retry
      · simp [executeChecked, h, increment] at hlen
        rw [List.cons_append, executeChecked, executeChecked, ite_eq_left h, ite_eq_left h,
          ih (next s z) zs hlen]
      · simp [executeChecked, h]

/-- Sampling a sufficiently long list of tapes up front gives exactly the
conditional state-transition law. This includes the final counter value. -/
theorem executeChecked_dist (tape : PMF α) (j m : ℕ) (s : σ) (pre : List α)
    (hm : j + 1 ≤ m) :
    (seqDist (fun _ => tape) m pre).map (executeChecked observe next j s) =
      checkedWithState (tapeStep tape observe next) j s := by
  induction j generalizing m s pre with
  | zero =>
    rw [checkedWithState]
    exact PMF.map_const _ _
  | succ j ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [seqDist, PMF.map_bind, checkedWithState, advanceWithState, tapeStep, PMF.bind_map]
      congr 1
      funext z
      rw [PMF.map_comp]
      dsimp only [Function.comp_apply]
      by_cases h : observe s z = .retry
      · rw [ite_eq_left h, ← ih m (next s z) (pre ++ [z]) (by omega), PMF.map_comp]
        congr 1
        funext zs
        simp [executeChecked, h]
      · rw [ite_eq_right h]
        refine Eq.trans ?_ (PMF.map_const (seqDist (fun _ => tape) m (pre ++ [z])) _)
        congr 1
        funext zs
        simp [executeChecked, h]

/-- The same law specializes to independent identically distributed
outcomes when the observation's marginal is fixed. -/
theorem executeChecked_dist_const (tape : PMF α) (μ : PMF CandidateOutcome)
    (he : ∀ s, tape.map (observe s) = μ) (j m : ℕ) (s : σ) (pre : List α)
    (hm : j + 1 ≤ m) :
    (seqDist (fun _ => tape) m pre).map (executeChecked observe next j s) =
      checkedTrace μ j := by
  rw [executeChecked_dist observe next tape j m s pre hm]
  exact checkedWithState_eq _ _ (fun t => (tapeStep_marginal tape observe next t).trans (he t)) j s

end FalconQ64.Math.FullRetry
