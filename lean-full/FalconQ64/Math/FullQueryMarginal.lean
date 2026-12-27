/-
A one-step event estimate for two sequential experiments. Private state
may be carried into the continuation, including state correlated with
the output of the current step.
-/
import FalconQ64.Math.EventTransfer

set_option autoImplicit false

namespace FalconQ64.Math.FullQueryProcess

open FalconQ64.Spec.PathDist
open scoped ENNReal

variable {α β γ ι : Type}

private theorem bind_prob (μ : PMF α) (f : α → PMF β) (E : Set β) :
    prob (μ.bind f) E = ∑' x, dens μ x * prob (f x) E := by
  unfold prob dens
  rw [PMF.toOuterMeasure_bind_apply, ENNReal.tsum_toReal_eq]
  · simp only [ENNReal.toReal_mul]
  · intro x
    apply ENNReal.mul_ne_top (μ.apply_ne_top _)
    rw [PMF.toOuterMeasure_apply]
    exact (f x).tsum_coe_indicator_ne_top _

private theorem bind_summable (μ : PMF α) (f : α → PMF β) (E : Set β) :
    Summable fun x => dens μ x * prob (f x) E :=
  Summable.of_nonneg_of_le (fun x => mul_nonneg ((dens_isProb μ).nonneg x) (prob_nonneg _ _))
    (fun x => mul_le_of_le_one_right ((dens_isProb μ).nonneg x) (prob_le_one _ _))
    (dens_isProb μ).summable

/-- A uniform continuation estimate averages over any common first step. -/
theorem bind_event_le (μ : PMF α) (f : α → PMF β) (g : α → PMF γ)
    (E : Set β) (F : Set γ) (c : ℝ) (h : ∀ x, prob (f x) E ≤ prob (g x) F + c) :
    prob (μ.bind f) E ≤ prob (μ.bind g) F + c := by
  rw [bind_prob, bind_prob]
  have hμ := dens_isProb μ
  calc ∑' x, dens μ x * prob (f x) E
      ≤ ∑' x, (dens μ x * prob (g x) F + dens μ x * c) := by
        refine (bind_summable μ f E).tsum_le_tsum ?_
          ((bind_summable μ g F).add (hμ.summable.mul_right c))
        intro x
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (h x) (hμ.nonneg x)
    _ = _ := by
        rw [(bind_summable μ g F).tsum_add (hμ.summable.mul_right c),
          tsum_mul_right, hμ.tsum_one, one_mul]

/-- A randomized continuation cannot increase total variation. The
positive part of the first-step density difference suffices. -/
theorem bind_tv_event_le (μ ν : PMF α) (f : α → PMF β) (E : Set β) :
    prob (μ.bind f) E ≤ prob (ν.bind f) E + tvPMF μ ν := by
  classical
  let A : Set α := {x | dens ν x ≤ dens μ x}
  have hμ := dens_isProb μ
  have hν := dens_isProb ν
  have hA := massOn_le_add_tvDist _ _ hμ hν A
  have hcmp : prob (μ.bind f) E - prob (ν.bind f) E ≤
      massOn (dens μ) A - massOn (dens ν) A := by
    unfold massOn
    rw [bind_prob, bind_prob, ← (bind_summable μ f E).tsum_sub (bind_summable ν f E),
      ← (hμ.summable.indicator A).tsum_sub (hν.summable.indicator A)]
    refine ((bind_summable μ f E).sub (bind_summable ν f E)).tsum_le_tsum ?_
      ((hμ.summable.indicator A).sub (hν.summable.indicator A))
    intro x
    rw [← sub_mul]
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      exact mul_le_of_le_one_right (sub_nonneg.mpr hx) (prob_le_one _ _)
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_le.mp hx).le) (prob_nonneg _ _)
  unfold tvPMF
  linarith

/-- Only the marginal of the richer first step needs to be close.
The continuation on the right can see the entire sampled state. -/
theorem bind_marginal_le (μ : PMF α) (ν : PMF ι) (π : ι → α)
    (f : α → PMF β) (g : ι → PMF γ) (E : Set β) (F : Set γ) (c δ : ℝ)
    (htv : tvPMF (ν.map π) μ ≤ δ)
    (h : ∀ x, prob (f (π x)) E ≤ prob (g x) F + c) :
    prob (μ.bind f) E ≤ prob (ν.bind g) F + (c + δ) := by
  have hrev : tvPMF μ (ν.map π) = tvPMF (ν.map π) μ := by
    unfold tvPMF tvDist
    simp only [abs_sub_comm (dens μ _)]
  have h1 := bind_tv_event_le μ (ν.map π) f E
  rw [hrev, PMF.bind_map] at h1
  have h2 := bind_event_le ν (fun x => f (π x)) g E F c h
  exact h1.trans ((add_le_add h2 htv).trans_eq (add_assoc _ _ _))

end FalconQ64.Math.FullQueryProcess
