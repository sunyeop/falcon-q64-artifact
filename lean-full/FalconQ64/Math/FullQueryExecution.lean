/-
The adaptive oracle as a deterministic program on independent attempt
tapes. Each call has its own supply of 2^64 tapes. Unused tapes, including
all the tapes of a call suppressed by the stopping rule, are ignored.
-/
import FalconQ64.Math.FullQueryStateStop
import FalconQ64.Math.FullRetryIndexed

set_option autoImplicit false

namespace FalconQ64.Math.FullQueryProcess

open FalconQ64.Spec.PathDist
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Refine.RustQueries (Reply)
open FalconQ64.Math.FullRetry (tapeStep executeWithExit executeWithExit_dist)

variable {σ α Ω : Type}

abbrev Observe (σ α : Type) := List Reply → ℕ → σ → α → CandidateOutcome

abbrev Update (σ α : Type) := List Reply → ℕ → σ → α → σ

/-- Deterministic execution. The implementation's output and the next
private state are read from the same tape on each executed attempt. -/
def executeQueries (observe : Observe σ α) (next : Update σ α) (stop : Stop) :
    List Reply → σ → List (List α) → List Reply
  | obs, _, [] => obs
  | obs, s, zs :: tail =>
    if stop obs then obs
    else
      let x := executeWithExit (observe obs) (next obs) 0 lastCounter s zs
      executeQueries observe next stop (obs ++ [(result x.1.2, x.1.1)]) x.2 tail

/-- Fresh per-attempt tapes under a given key, independent across calls. -/
noncomputable def queryTapes (tape : PMF α) (q : ℕ) : PMF (List (List α)) :=
  seqDist (fun _ => seqDist (fun _ => tape) (lastCounter+1) []) q []

noncomputable def queryStep (tape : PMF α) (observe : Observe σ α) (next : Update σ α) :
    Stateful σ := fun obs r => tapeStep tape (observe obs r) (next obs r)

/-- Conditional law at any public history, including a nonempty one. -/
theorem executeQueries_dist (tape : PMF α) (observe : Observe σ α) (next : Update σ α)
    (stop : Stop) (q : ℕ) (pre : List (List α)) (obs : List Reply) (s : σ) :
    (seqDist (fun _ => seqDist (fun _ => tape) (lastCounter+1) []) q pre).map
        (executeQueries observe next stop obs s) =
      stoppedWithState (queryStep tape observe next) stop q obs s := by
  induction q generalizing pre obs s with
  | zero => simp [seqDist, PMF.pure_map, stoppedWithState, executeQueries]
  | succ q ih =>
    by_cases h : stop obs = true
    · have hc : executeQueries observe next stop obs s = Function.const (List (List α)) obs := by
        funext zs
        cases zs <;> simp [executeQueries, h]
      rw [hc, PMF.map_const, stoppedWithState, ite_eq_left h]
    · rw [seqDist, PMF.map_bind, stoppedWithState, ite_eq_right h]
      have he : (seqDist (fun _ => tape) (lastCounter+1) []).map
          (executeWithExit (observe obs) (next obs) 0 lastCounter s) =
          traceWithExit (queryStep tape observe next obs) 0 lastCounter s :=
        executeWithExit_dist (observe obs) (next obs) tape 0 lastCounter s []
      rw [← he, PMF.bind_map]
      congr 1
      funext zs
      rw [PMF.map_comp]
      simp only [Function.comp_def, executeQueries, ite_eq_right h]
      exact ih (pre ++ [zs]) _ _

/-- The observable joint experiment from a common key and adversary
coins, with both the implementation and the adversary deterministic
given the private state and tapes. -/
noncomputable def execution (μ : PMF Ω) (tape : Ω → PMF α)
    (observe : Ω → Observe σ α) (next : Ω → Update σ α) (start : Ω → σ) (stop : Ω → Stop)
    (q : ℕ) : PMF (Ω × List Reply) :=
  experiment μ fun ω => (queryTapes (tape ω) q).map
    (executeQueries (observe ω) (next ω) (stop ω) [] (start ω))

theorem execution_eq (μ : PMF Ω) (tape : Ω → PMF α)
    (observe : Ω → Observe σ α) (next : Ω → Update σ α) (start : Ω → σ) (stop : Ω → Stop)
    (q : ℕ) :
    execution μ tape observe next start stop q =
      stoppedCallsWithState μ (fun ω => queryStep (tape ω) (observe ω) (next ω)) start stop q := by
  unfold execution stoppedCallsWithState queryTapes
  congr 1
  funext ω
  exact executeQueries_dist _ _ _ _ _ _ _ _

theorem execution_length (μ : PMF Ω) (tape : Ω → PMF α)
    (observe : Ω → Observe σ α) (next : Ω → Update σ α) (start : Ω → σ) (stop : Ω → Stop)
    (q : ℕ) (z : Ω × List Reply) (hz : z ∈ (execution μ tape observe next start stop q).support) :
    z.2.length ≤ q := by
  rw [execution_eq] at hz
  exact stoppedCallsWithState_length _ _ _ _ _ _ hz

end FalconQ64.Math.FullQueryProcess
