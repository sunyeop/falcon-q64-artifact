/-
A sequence of fresh tapes with adaptively chosen requests. The current
tape determines both an exceptional event and the next recorded outcome.
The two can be correlated. Only the conditional event bound is needed.
-/
import FalconQ64.Math.EventTransfer
import FalconQ64.Cert.FullQueryNumbers

set_option autoImplicit false

namespace FalconQ64.Math.FullRegular

open FalconQ64.Spec.PathDist
open FalconQ64.Cert.FullQueryLoss (window)
open scoped ENNReal

variable {α β : Type}

private theorem finite_event (μ : PMF α) (A : Set α) : μ.toOuterMeasure A ≠ ∞ := by
  apply ne_top_of_le_ne_top ENNReal.one_ne_top
  rw [PMF.toOuterMeasure_apply]
  exact (tsum_le_tsum fun x =>
    Set.indicator_le_self' (fun _ _ => zero_le) x).trans (PMF.tsum_coe _).le

theorem prob_map (μ : PMF α) (f : α → β) (A : Set β) :
    prob (μ.map f) A = prob μ (f ⁻¹' A) := by
  simp only [prob, PMF.toOuterMeasure_map_apply]

theorem prob_bind_le (μ : PMF α) (κ : α → PMF β) (A : Set β)
    (u : ℝ) (h : ∀ x ∈ μ.support, prob (κ x) A ≤ u) : prob (μ.bind κ) A ≤ u := by
  obtain ⟨a, ha⟩ := μ.support_nonempty
  have hu := (prob_nonneg _ _).trans (h a ha)
  have hs : (μ.bind κ).toOuterMeasure A ≤ ENNReal.ofReal u := by
    rw [PMF.toOuterMeasure_bind_apply]
    calc
      _ ≤ ∑' x, μ x * ENNReal.ofReal u := by
        apply tsum_le_tsum
        intro x
        by_cases hx : x ∈ μ.support
        · have ht := ENNReal.ofReal_le_ofReal (h x hx)
          rw [prob, ENNReal.ofReal_toReal (finite_event _ _)] at ht
          exact mul_le_mul_right ht _
        · simp [(PMF.apply_eq_zero_iff _ _).2 hx]
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hs).trans_eq (ENNReal.toReal_ofReal hu)

theorem prob_congr_support (μ : PMF α) (A B : Set α)
    (h : ∀ x ∈ μ.support, x ∈ A ↔ x ∈ B) : prob μ A = prob μ B := by
  classical
  rw [prob_eq_massOn, prob_eq_massOn]
  unfold massOn
  apply tsum_congr
  intro x
  by_cases hx : x ∈ μ.support
  · simp only [Set.indicator_apply, h x hx]
  · simp [dens, Set.indicator_apply, (PMF.apply_eq_zero_iff _ _).2 hx]

private theorem prob_union (μ : PMF α) (A B : Set α) :
    prob μ (A ∪ B) ≤ prob μ A + prob μ B := by
  unfold prob
  rw [← ENNReal.toReal_add (finite_event μ A) (finite_event μ B)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finite_event μ A, finite_event μ B⟩)
    (MeasureTheory.measure_union_le A B)

/-- Two functions of one random tape may disagree only on the exceptional
set. Values off the support are irrelevant. -/
theorem tv_of_agrees (μ : PMF α) (observe model : α → β) (bad : Set α)
    (hagrees : ∀ x ∈ μ.support, x ∉ bad → observe x = model x) :
    tvPMF (μ.map observe) (μ.map model) ≤ prob μ bad := by
  let good := μ.support ∩ badᶜ
  have hprob : prob μ goodᶜ = prob μ bad := by
    apply prob_congr_support
    intro x hx
    simp [good, hx]
  rw [tvPMF, dens_map, dens_map]
  refine (tvDist_pushR_disagree observe model (dens μ) (dens_isProb μ) good
    (fun x hx => hagrees x hx.1 hx.2)).trans ?_
  rw [← prob_eq_massOn, hprob]

section Adaptive

variable [Inhabited α] (bad : List β → α → Prop) (out : List β → α → β)

/-- The next state depends on the observed output of the current tape. -/
def anyHit : ℕ → List β → List α → Prop
  | 0, _, _ => False
  | m + 1, h, xs =>
    bad h (xs.headD default) ∨ anyHit m (h ++ [out h (xs.headD default)]) xs.tail

/-- A union bound on adaptive attempts, uniform over the previous history. -/
theorem anyHit_le (μ : PMF α) (u : ℝ) (hb : ∀ h, prob μ {x | bad h x} ≤ u) :
    ∀ m h pre, prob (seqDist (fun _ => μ) m pre) {xs | anyHit bad out m h xs} ≤ m * u := by
  intro m
  induction m with
  | zero =>
    intro h pre
    have he : {xs | anyHit bad out 0 h xs} = ∅ := rfl
    rw [he]
    simp [prob]
  | succ m ih =>
    intro h pre
    let ν := seqDist (fun _ => μ) (m + 1) pre
    let A : Set (List α) := {xs | bad h (xs.headD default)}
    let B : Set (List α) := {xs | anyHit bad out m (h ++ [out h (xs.headD default)]) xs.tail}
    have ha : prob ν A ≤ u := by
      have he : ν.map (fun xs => xs.headD default) = μ := by
        unfold ν
        rw [seqDist, PMF.map_bind]
        conv_rhs => rw [← PMF.bind_pure μ]
        congr 1
        funext x
        rw [PMF.map_comp]
        exact PMF.map_const _ _
      change prob ν ((fun xs : List α => xs.headD default) ⁻¹' {x | bad h x}) ≤ u
      rw [← prob_map, he]
      exact hb h
    have hb' : prob ν B ≤ m * u := by
      unfold ν
      rw [seqDist]
      apply prob_bind_le
      intro x _
      rw [prob_map]
      exact ih (h ++ [out h x]) (pre ++ [x])
    change prob ν (A ∪ B) ≤ _
    refine (prob_union ν A B).trans ((add_le_add ha hb').trans_eq ?_)
    push_cast
    ring

end Adaptive

/-- The window for 2^64 signing queries is larger than 2^64 attempts but
smaller than 2^65. The additional bit is charged to this exceptional event. -/
theorem irregular_le :
    (window : ℝ) * (2 : ℝ) ^ (-(1783 : ℝ)) ≤ (2 : ℝ) ^ (-(1718 : ℝ)) := by
  have hn : window ≤ 2 ^ 65 := by decide +kernel
  have hpow : (2 : ℝ) ^ (-(1718 : ℝ)) =
      (2 : ℝ) ^ (65 : ℕ) * (2 : ℝ) ^ (-(1783 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    congr 1
    norm_num
  rw [hpow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)

end FalconQ64.Math.FullRegular
