/-
Adaptive early stopping for the full signing-query theorem. The decision
to stop is made on completed replies only. The stopped oracle is defined
recursively and proved equal to an observation of the q-call experiment,
including when the adversary makes no requests.
-/
import FalconQ64.Math.FullQueryProcess

set_option autoImplicit false

namespace FalconQ64.Math.FullQueryProcess

open FalconQ64.Spec.PathDist
open FalconQ64.Refine.RustQueries (Reply)

/-- A stopping rule, applied before beginning each call. -/
abbrev Stop := List Reply → Bool

/-- Consume a list of additional responses until the adversary stops. -/
def untilStop (stop : Stop) (obs : List Reply) : List Reply → List Reply
  | [] => obs
  | o :: xs => if stop obs then obs else untilStop stop (obs ++ [o]) xs

/-- Perform at most q calls. A stop incurs no subsequent trials. -/
noncomputable def stopped (T : Traces) (stop : Stop) : ℕ → List Reply → PMF (List Reply)
  | 0, obs => PMF.pure obs
  | q + 1, obs =>
    if stop obs then PMF.pure obs
    else (T obs 0).bind fun x => stopped T stop q (obs ++ [(result x.2, x.1)])

theorem complete_prefix (T : Traces) (q : ℕ) (obs : List Reply) (r : ℕ)
    (ys : List Reply) (hy : ys ∈ (complete T q obs r).support) :
    ∃ zs, ys = obs ++ zs := by
  induction q generalizing obs r with
  | zero =>
    simp [complete] at hy
    exact ⟨[], by simp [hy]⟩
  | succ q ih =>
    rw [complete] at hy
    obtain ⟨x, _, hx⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
    obtain ⟨zs, hz⟩ := ih _ _ hx
    exact ⟨(result x.2, r + x.1) :: zs, by simpa using hz⟩

theorem map_congr_support {α β : Type} (p : PMF α) (f g : α → β)
    (h : ∀ x ∈ p.support, f x = g x) : p.map f = p.map g := by
  classical
  ext y
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ p.support
  · rw [h x hx]
  · simp [(PMF.apply_eq_zero_iff _ _).mpr hx]

theorem stopped_eq_map (T : Traces) (stop : Stop) (q : ℕ) (obs : List Reply) :
    stopped T stop q obs =
      (complete T q obs 0).map (fun ys => untilStop stop obs (ys.drop obs.length)) := by
  induction q generalizing obs with
  | zero => simp [stopped, complete, PMF.pure_map, untilStop]
  | succ q ih =>
    by_cases h : stop obs = true
    · have hc : (fun ys : List Reply => untilStop stop obs (ys.drop obs.length)) =
          Function.const (List Reply) obs := by
        funext ys
        cases ys.drop obs.length <;> simp [untilStop, h]
      rw [stopped, ite_eq_left h, hc, PMF.map_const]
    · rw [stopped, ite_eq_right h, complete, PMF.map_bind]
      congr 1
      funext x
      rw [ih, Nat.zero_add]
      apply map_congr_support
      intro ys hy
      obtain ⟨zs, rfl⟩ := complete_prefix _ _ _ _ _ hy
      rw [List.drop_left, List.append_assoc, List.drop_left]
      simp [untilStop, h]

theorem stopped_length (T : Traces) (stop : Stop) (q : ℕ) (obs : List Reply)
    (ys : List Reply) (hy : ys ∈ (stopped T stop q obs).support) :
    ys.length ≤ obs.length + q := by
  induction q generalizing obs with
  | zero =>
    simp [stopped] at hy
    simp [hy]
  | succ q ih =>
    rw [stopped] at hy
    split at hy
    · simp at hy
      simp [hy]
    · obtain ⟨x, _, hx⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
      have h := ih _ hx
      simp only [List.length_append, List.length_singleton] at h
      omega

variable {Ω : Type}

/-- A common environment and up to q queries with an adaptive stopping time. -/
noncomputable def stoppedCalls (μ : PMF Ω) (T : Ω → Traces) (stop : Ω → Stop)
    (q : ℕ) : PMF (Ω × List Reply) :=
  experiment μ fun ω => stopped (T ω) (stop ω) q []

theorem stoppedCalls_length (μ : PMF Ω) (T : Ω → Traces) (stop : Ω → Stop)
    (q : ℕ) (z : Ω × List Reply) (hz : z ∈ (stoppedCalls μ T stop q).support) :
    z.2.length ≤ q := by
  obtain ⟨ω, _, hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  obtain ⟨ys, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
  simpa using stopped_length (T ω) (stop ω) q [] ys hy

def truncate (stop : Ω → Stop) (x : Ω × List Reply) : Ω × List Reply :=
  (x.1, untilStop (stop x.1) [] x.2)

theorem stoppedCalls_eq_map (μ : PMF Ω) (T : Ω → Traces) (stop : Ω → Stop)
    (q : ℕ) : stoppedCalls μ T stop q = (calls μ T q).map (truncate stop) := by
  unfold stoppedCalls calls experiment
  rw [PMF.map_bind]
  congr 1
  funext ω
  dsimp only
  rw [stopped_eq_map, PMF.map_comp, PMF.map_comp]
  rfl

/-- Event transfer for a deterministic stopping rule given the common
coins. Neither oracle needs to continue making actual queries after a stop. -/
theorem stoppedCalls_transfer (μ : PMF Ω) (I Q : Ω → Traces) (stop : Ω → Stop)
    (q : ℕ) (F : Set (Ω × List Reply)) {p b : ℝ}
    (h : ∀ E, prob (calls μ I q) E ≤ p → prob (calls μ Q q) E ≤ b)
    (hi : prob (stoppedCalls μ I stop q) F ≤ p) :
    prob (stoppedCalls μ Q stop q) F ≤ b := by
  rw [stoppedCalls_eq_map, prob, PMF.toOuterMeasure_map_apply] at hi ⊢
  exact h (truncate stop ⁻¹' F) hi

end FalconQ64.Math.FullQueryProcess
