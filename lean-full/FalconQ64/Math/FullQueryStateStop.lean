/-
Observation of completed replies when the implementation keeps private
state and the adversary may stop before any query.
-/
import FalconQ64.Math.FullQueryState
import FalconQ64.Math.FullQueryStopping

set_option autoImplicit false

namespace FalconQ64.Math.FullQueryProcess

open FalconQ64.Spec.PathDist
open FalconQ64.Refine.RustQueries (Reply)

variable {σ Ω : Type}

/-- Stop decisions are made before issuing the next query, using only
the publicly released responses. Nothing is drawn at a stopped state. -/
noncomputable def stoppedWithState (b : Stateful σ) (stop : Stop) :
    ℕ → List Reply → σ → PMF (List Reply)
  | 0, obs, _ => PMF.pure obs
  | q + 1, obs, s =>
    if stop obs then PMF.pure obs
    else (traceWithExit (b obs) 0 lastCounter s).bind fun x =>
      stoppedWithState b stop q (obs ++ [(result x.1.2, x.1.1)]) x.2

theorem completeWithState_prefix (b : Stateful σ) (q : ℕ) (obs : List Reply) (r : ℕ)
    (s : σ) (ys : List Reply) (hy : ys ∈ (completeWithState b q obs r s).support) :
    ∃ zs, ys = obs ++ zs := by
  induction q generalizing obs r s with
  | zero =>
    simp [completeWithState] at hy
    exact ⟨[], by simp [hy]⟩
  | succ q ih =>
    rw [completeWithState] at hy
    obtain ⟨x, _, hx⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
    obtain ⟨zs, hz⟩ := ih _ _ _ hx
    exact ⟨(result x.1.2, r + x.1.1) :: zs, by simpa using hz⟩

theorem stoppedWithState_eq_map (b : Stateful σ) (stop : Stop) (q : ℕ)
    (obs : List Reply) (s : σ) :
    stoppedWithState b stop q obs s =
      (completeWithState b q obs 0 s).map (fun ys => untilStop stop obs (ys.drop obs.length)) := by
  induction q generalizing obs s with
  | zero => simp [stoppedWithState, completeWithState, PMF.pure_map, untilStop]
  | succ q ih =>
    by_cases h : stop obs = true
    · have hc : (fun ys : List Reply => untilStop stop obs (ys.drop obs.length)) =
          Function.const (List Reply) obs := by
        funext ys
        cases ys.drop obs.length <;> simp [untilStop, h]
      rw [stoppedWithState, ite_eq_left h, hc, PMF.map_const]
    · rw [stoppedWithState, ite_eq_right h, completeWithState, Nat.sub_zero, PMF.map_bind]
      congr 1
      funext x
      rw [ih, Nat.zero_add]
      apply map_congr_support
      intro ys hy
      obtain ⟨zs, rfl⟩ := completeWithState_prefix _ _ _ _ _ _ hy
      rw [List.drop_left, List.append_assoc, List.drop_left]
      simp [untilStop, h]

noncomputable def stoppedCallsWithState (μ : PMF Ω) (b : Ω → Stateful σ)
    (start : Ω → σ) (stop : Ω → Stop) (q : ℕ) : PMF (Ω × List Reply) :=
  experiment μ fun ω => stoppedWithState (b ω) (stop ω) q [] (start ω)

theorem stoppedCallsWithState_eq_map (μ : PMF Ω) (b : Ω → Stateful σ) (start : Ω → σ)
    (stop : Ω → Stop) (q : ℕ) :
    stoppedCallsWithState μ b start stop q = (callsWithState μ b start q).map (truncate stop) := by
  unfold stoppedCallsWithState callsWithState experiment
  rw [PMF.map_bind]
  congr 1
  funext ω
  dsimp only
  rw [stoppedWithState_eq_map, PMF.map_comp, PMF.map_comp]
  rfl

theorem untilStop_length (stop : Stop) (obs ys : List Reply) :
    (untilStop stop obs ys).length ≤ obs.length + ys.length := by
  induction ys generalizing obs with
  | nil => simp [untilStop]
  | cons x xs ih =>
    rw [untilStop]
    split
    · omega
    · have hi := ih (obs ++ [x])
      simp only [List.length_append, List.length_singleton] at hi
      rw [List.length_cons]
      omega

theorem stoppedCallsWithState_length (μ : PMF Ω) (b : Ω → Stateful σ) (start : Ω → σ)
    (stop : Ω → Stop) (q : ℕ) (z : Ω × List Reply)
    (hz : z ∈ (stoppedCallsWithState μ b start stop q).support) :
    z.2.length ≤ q := by
  rw [stoppedCallsWithState_eq_map] at hz
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  simpa [truncate, callsWithState_length μ b start q y hy] using untilStop_length (stop y.1) [] y.2

theorem stoppedCallsWithState_transfer (μ : PMF Ω) (I : Ω → Traces) (b : Ω → Stateful σ)
    (start : Ω → σ) (stop : Ω → Stop) (q : ℕ) (F : Set (Ω × List Reply)) {p d : ℝ}
    (h : ∀ E, prob (calls μ I q) E ≤ p → prob (callsWithState μ b start q) E ≤ d)
    (hi : prob (stoppedCalls μ I stop q) F ≤ p) :
    prob (stoppedCallsWithState μ b start stop q) F ≤ d := by
  rw [stoppedCalls_eq_map, prob, PMF.toOuterMeasure_map_apply] at hi
  rw [stoppedCallsWithState_eq_map, prob, PMF.toOuterMeasure_map_apply]
  exact h (truncate stop ⁻¹' F) hi

end FalconQ64.Math.FullQueryProcess
