/-
One checked call with an explicit attempt index and retained exit state.
The last tape is consumed even though the counter check forces failure.
Projecting to the public reply gives the single-call process of Proposition 3.
-/
import FalconQ64.Math.FullRetryExecution
import FalconQ64.Math.FullQueryState

set_option autoImplicit false

namespace FalconQ64.Math.FullRetry

open FalconQ64.Spec.PathDist
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Math.FullQueryProcess (traceWithExit)

variable {σ α : Type}

/-- Include the retry index in the private state of a single call. -/
noncomputable def indexStep (step : ℕ → Transition σ) : Transition (ℕ × σ) :=
  fun u => (step u.1 u.2).map fun x => (x.1, u.1 + 1, x.2)

theorem marginal_indexStep (step : ℕ → Transition σ) (r : ℕ) (s : σ) :
    marginal (indexStep step) (r,s) = marginal (step r) s := by
  rw [marginal, indexStep, PMF.map_comp]
  rfl

/-- Only the ordinary attempt indices matter for the public result.
The actual last transition can change the state on exit. -/
theorem traceWithExit_fst_of_agree (step other : ℕ → Transition σ) (r j : ℕ) (s : σ)
    (h : ∀ i, r ≤ i → i < r + j → step i = other i) :
    (traceWithExit step r j s).map Prod.fst = checkedWithState (indexStep other) j (r,s) := by
  induction j generalizing r s with
  | zero =>
    rw [traceWithExit, PMF.map_comp, checkedWithState]
    exact PMF.map_const _ _
  | succ j ih =>
    rw [traceWithExit, checkedWithState, advanceWithState, PMF.map_bind, h r le_rfl (by omega)]
    conv => rhs; lhs; rw [indexStep]
    rw [PMF.bind_map]
    congr 1
    funext x
    dsimp only [Function.comp_apply]
    by_cases hx : x.1 = .retry
    · have he := ih (r+1) x.2 (fun i hlo hhi => h i (by omega) (by omega))
      rw [ite_eq_left hx, ite_eq_left hx, ← he, PMF.map_comp, PMF.map_comp]
      rfl
    · rw [ite_eq_right hx, ite_eq_right hx, PMF.pure_map]

/-- The per-query bounds apply to the same completed-call transition used
by the adaptive query process, including an index-dependent reader. -/
theorem traceWithExit_fst_indexed (step : ℕ → Transition σ) (r j : ℕ) (s : σ) :
    (traceWithExit step r j s).map Prod.fst = checkedWithState (indexStep step) j (r,s) :=
  traceWithExit_fst_of_agree step step r j s (fun _ _ _ => rfl)

variable (observe : ℕ → σ → α → CandidateOutcome) (next : ℕ → σ → α → σ)

/-- A deterministic checked loop returning both the disclosed outcome
and the private state forwarded to the next request. -/
def executeWithExit : ℕ → ℕ → σ → List α → Reply × σ
  | _, _, s, [] => ((0, .arithmeticFailure), s)
  | r, 0, s, z :: _ => ((0, .arithmeticFailure), next r s z)
  | r, j+1, s, z :: zs =>
    if observe r s z = .retry then
      let x := executeWithExit (r+1) j (next r s z) zs
      (increment x.1, x.2)
    else ((0, observe r s z), next r s z)

/-- For each possible starting retry index, sample j+1 tapes ahead of time.
The loop may use its current tape to update the state even on failure. -/
theorem executeWithExit_dist (tape : PMF α) (r j : ℕ) (s : σ) (pre : List α) :
    (seqDist (fun _ => tape) (j+1) pre).map (executeWithExit observe next r j s) =
      traceWithExit (fun a => tapeStep tape (observe a) (next a)) r j s := by
  induction j generalizing r s pre with
  | zero =>
    rw [seqDist, PMF.map_bind, traceWithExit, tapeStep, PMF.map_comp]
    conv_rhs => rw [← PMF.bind_pure tape, PMF.map_bind]
    congr 1
    funext z
    rw [PMF.map_comp, PMF.pure_map]
    exact PMF.map_const _ _
  | succ j ih =>
    rw [seqDist, PMF.map_bind, traceWithExit]
    conv => rhs; lhs; rw [tapeStep]
    rw [PMF.bind_map]
    congr 1
    funext z
    rw [PMF.map_comp]
    dsimp only [Function.comp_apply]
    by_cases h : observe r s z = .retry
    · rw [ite_eq_left h, ← ih (r+1) (next r s z) (pre ++ [z]), PMF.map_comp]
      congr 1
      funext zs
      simp [executeWithExit, h]
    · rw [ite_eq_right h]
      refine Eq.trans ?_ (PMF.map_const (seqDist (fun _ => tape) (j+1) (pre ++ [z])) _)
      congr 1
      funext zs
      simp [executeWithExit, h]

end FalconQ64.Math.FullRetry
