/-
An implementation is allowed to retain private state across attempts and
across completed calls. The terminal u64 attempt is executed and its
output censored, while the state change is retained. No result here
requires independence of a retained state and the tape just consumed.
-/
import FalconQ64.Math.FullQueryProcess
import FalconQ64.Math.FullRetryState

set_option autoImplicit false

namespace FalconQ64.Math.FullQueryProcess

open FalconQ64.Spec.PathDist
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Refine.RustQueries (Reply)

variable {σ Ω : Type}

/-- The external state input can include the reader, work buffers, and
all other private variables. The natural number is the retry index. -/
abbrev Stateful (σ : Type) := List Reply → ℕ → FullRetry.Transition σ

/-- Return the public trace and the final state. The parameters r and j
are the current retry index and the number of ordinary attempts left. -/
noncomputable def traceWithExit (step : ℕ → FullRetry.Transition σ) :
    ℕ → ℕ → σ → PMF (FullRetry.Reply × σ)
  | r, 0, s => (step r s).map fun x => ((0, .arithmeticFailure), x.2)
  | r, j+1, s => (step r s).bind fun x =>
      if x.1 = .retry then
        (traceWithExit step (r+1) j x.2).map (fun y => (FullRetry.increment y.1, y.2))
      else PMF.pure ((0, x.1), x.2)

/-- Under a time-homogeneous transition this gives exactly the checked
single-call law used to prove the first-attempt and failure bounds. -/
theorem traceWithExit_fst (step : FullRetry.Transition σ) (r j : ℕ) (s : σ) :
    (traceWithExit (fun _ => step) r j s).map Prod.fst = FullRetry.checkedWithState step j s := by
  induction j generalizing r s with
  | zero =>
    rw [traceWithExit, PMF.map_comp, FullRetry.checkedWithState]
    exact PMF.map_const _ _
  | succ j ih =>
    rw [traceWithExit, FullRetry.checkedWithState, FullRetry.advanceWithState, PMF.map_bind]
    congr 1
    funext x
    by_cases hx : x.1 = .retry
    · rw [ite_eq_left hx, ite_eq_left hx, ← ih (r+1) x.2, PMF.map_comp, PMF.map_comp]
      rfl
    · rw [ite_eq_right hx, ite_eq_right hx, PMF.pure_map]

/-- q completed calls from a public observation prefix and a private
state. A response resets only the per-call counter to zero. -/
noncomputable def completeWithState (b : Stateful σ) :
    ℕ → List Reply → ℕ → σ → PMF (List Reply)
  | 0, obs, _, _ => PMF.pure obs
  | q+1, obs, r, s => (traceWithExit (b obs) r (lastCounter - r) s).bind fun x =>
      completeWithState b q (obs ++ [(result x.1.2, r + x.1.1)]) 0 x.2

theorem completeWithState_length (b : Stateful σ) (q : ℕ) (obs : List Reply) (r : ℕ)
    (s : σ) (ys : List Reply) (hy : ys ∈ (completeWithState b q obs r s).support) :
    ys.length = obs.length + q := by
  induction q generalizing obs r s with
  | zero =>
    simp [completeWithState] at hy
    simp [hy]
  | succ q ih =>
    rw [completeWithState] at hy
    obtain ⟨x, _, hx⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
    rw [ih _ _ _ hx, List.length_append, List.length_singleton]
    omega

theorem completeWithState_step (b : Stateful σ) (q : ℕ) (obs : List Reply) (r : ℕ)
    (hr : r < lastCounter) (s : σ) :
    completeWithState b (q+1) obs r s = (b obs r s).bind fun x =>
      if x.1 = .retry then completeWithState b (q+1) obs (r+1) x.2
      else completeWithState b q (obs ++ [(result x.1, r)]) 0 x.2 := by
  rw [completeWithState, show lastCounter - r = lastCounter - (r+1) + 1 by omega,
    traceWithExit, PMF.bind_bind]
  congr 1
  funext x
  by_cases hx : x.1 = .retry
  · rw [ite_eq_left hx, ite_eq_left hx, PMF.bind_map, completeWithState]
    congr 1
    funext y
    simp [FullRetry.increment, show r + (y.1.1 + 1) = r + 1 + y.1.1 by omega]
  · rw [ite_eq_right hx, ite_eq_right hx, PMF.pure_bind]
    rfl

noncomputable def callsWithState (μ : PMF Ω) (b : Ω → Stateful σ) (start : Ω → σ)
    (q : ℕ) : PMF (Ω × List Reply) :=
  experiment μ fun ω => completeWithState (b ω) q [] 0 (start ω)

theorem callsWithState_length (μ : PMF Ω) (b : Ω → Stateful σ) (start : Ω → σ)
    (q : ℕ) (z : Ω × List Reply) (hz : z ∈ (callsWithState μ b start q).support) :
    z.2.length = q := by
  obtain ⟨ω, _, hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  obtain ⟨ys, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
  simpa using completeWithState_length (b ω) q [] 0 (start ω) ys hy

end FalconQ64.Math.FullQueryProcess
