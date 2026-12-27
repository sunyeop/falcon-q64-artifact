/-
Transcript mass for the uncapped ideal oracle. There is no distinguished
reply on a query that never succeeds. The sum only ranges over finite
numbers of retries followed by a signature. It is a probability law
when the calls encountered in the experiment terminate almost surely.
-/
import FalconQ64.Math.FullReachable

set_option autoImplicit false

namespace FalconQ64.Math.FullIdeal

open FalconQ64.Spec.PathDist
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Refine.RustQueries (Reply)
open FalconQ64.Math.FullQueryProcess
open scoped ENNReal

/-- Joint mass of j retries followed by success with signature s. -/
noncomputable def replyMass (p : PMF CandidateOutcome) (j : ℕ) (s : List ℕ) : ℝ≥0∞ :=
  p .retry ^ j * p (.accept s)

/-- Public history with completed signatures, including each retry count.
The budget counts calls. A stopped adversary has no more continuations. -/
noncomputable def weight (a : Requests) (stop : Stop) :
    ℕ → List Reply → List Reply → ℝ≥0∞
  | 0, obs, ys => if obs = ys then 1 else 0
  | q + 1, obs, ys =>
    if stop obs then (if obs = ys then 1 else 0) else
      ∑' js : ℕ × List ℕ, replyMass (a obs) js.1 js.2 *
        weight a stop q (obs ++ [(some js.2, js.1)]) ys

/-- Only the reachable prefixes are required to have normalized calls. -/
structure Models (a : Requests) (stop : Stop) (q : ℕ) (T : Traces) : Prop where
  calls : ∀ obs, Reach (traceNext T) stop obs → obs.length < q → stop obs = false →
    (a obs) .arithmeticFailure = 0 ∧
    ∃ hr : prob (a obs) {.retry} < 1, T obs 0 = FullRetry.ordinaryTrace (a obs) hr

private def accepted (js : ℕ × List ℕ) : FullRetry.Reply := (js.1, .accept js.2)

private theorem accepted_inj : Function.Injective accepted := by
  rintro ⟨j, s⟩ ⟨j', s'⟩ he
  simpa [accepted] using he

variable {a : Requests} {stop : Stop} {q : ℕ} {T : Traces}

theorem Models.stopped_mass (h : Models a stop q T)
    (k : ℕ) (obs ys : List Reply) (hr : Reach (traceNext T) stop obs)
    (hk : k + obs.length ≤ q) :
    stopped T stop k obs ys = weight a stop k obs ys := by
  induction k generalizing obs with
  | zero => simp [stopped, weight, PMF.pure_apply, eq_comm]
  | succ k ih =>
    by_cases hs : stop obs = true
    · simp [stopped, weight, hs, PMF.pure_apply, eq_comm]
    have hf := Bool.eq_false_iff.mpr hs
    obtain ⟨hbad, hp, he⟩ := h.calls obs hr (by omega) hf
    rw [stopped, ite_eq_right hs, weight, ite_eq_right hs, PMF.bind_apply]
    rw [← accepted_inj.tsum_eq ?supp]
    case supp =>
      rintro ⟨j, o⟩ ho
      cases o with
      | accept s => exact ⟨(j, s), rfl⟩
      | retry | arithmeticFailure =>
        simp [he, FullRetry.ordinaryTrace_apply, FullRetry.responseMass, hbad] at ho
    apply tsum_congr
    rintro ⟨j, s⟩
    have hv : T obs 0 (accepted (j, s)) = replyMass (a obs) j s := by
      simp [he, accepted, FullRetry.ordinaryTrace_apply, FullRetry.responseMass, replyMass]
    rw [hv]
    by_cases ht : replyMass (a obs) j s = 0
    · simp [ht]
    have hsup : (some s, j) ∈ traceNext T obs :=
      ⟨accepted (j,s), by change T obs 0 (accepted (j,s)) ≠ 0; rwa [hv], rfl⟩
    exact congrArg (replyMass (a obs) j s * ·)
      (ih _ (hr.step hf hsup) (by simp; omega))

theorem Models.total (h : Models a stop q T) :
    ∑' ys, weight a stop q [] ys = 1 := by
  simp_rw [← h.stopped_mass q [] _ .start (by simp)]
  exact PMF.tsum_coe _

/-- Probability calculated from the public history mass alone. -/
noncomputable def event (a : Requests) (stop : Stop) (q : ℕ) (E : Set (List Reply)) : ℝ :=
  (∑' ys, E.indicator (weight a stop q []) ys).toReal

theorem Models.probability (h : Models a stop q T) (E : Set (List Reply)) :
    prob (stopped T stop q []) E = event a stop q E := by
  have hx : ⇑(stopped T stop q []) = weight a stop q [] :=
    funext fun ys => h.stopped_mass q [] ys .start (by simp)
  rw [prob, PMF.toOuterMeasure_apply, hx, event]

variable {Ω : Type}

/-- A common distribution on the outer coins. Off-support points do
not have to carry a productive process. -/
theorem prob_stopped (μ : PMF Ω) (A : Ω → Requests) (H : Ω → Traces)
    (halt : Ω → Stop) (q : ℕ) (E : Set (Ω × List Reply))
    (h : ∀ ω ∈ μ.support, Models (A ω) (halt ω) q (H ω)) :
    prob (stoppedCalls μ H halt q) E =
      ∑' ω, dens μ ω * event (A ω) (halt ω) q {ys | (ω, ys) ∈ E} := by
  rw [stoppedCalls, prob_experiment]
  refine tsum_congr fun ω => ?_
  by_cases hw : ω ∈ μ.support
  · rw [(h ω hw).probability]
  · simp [dens, (PMF.apply_eq_zero_iff _ _).mpr hw]

end FalconQ64.Math.FullIdeal
