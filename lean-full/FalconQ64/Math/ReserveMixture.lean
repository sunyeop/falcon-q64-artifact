/-
Appendix C.5. After an output is observed the law of the remaining outputs
is a mixture over the possible successor states. Lift just one step, keep
the tail observable, then apply the convexity inequality on each fibre.
-/
import FalconQ64.Math.FullReserveConvex

set_option autoImplicit false

namespace FalconQ64.Math.ReserveMixture

open FalconQ64.Spec.PathDist
open scoped ENNReal

variable {ι α : Type}

/-- Density of a joint first transition and a conditional tail. -/
theorem experiment_dens (μ : PMF ι) (q : ι → PMF (List α)) (a : ι) (xs : List α) :
    dens (experiment μ q) (a, xs) = dens μ a * dens (q a) xs := by
  classical
  unfold experiment dens
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single xs]
    · rw [ite_eq_left rfl, ENNReal.toReal_mul]
    · intro ys hy
      rw [ite_eq_right (fun e => hy (Prod.mk.inj e).2.symm)]
  · intro b hb
    have h : ∀ ys : List α, (a, xs) ≠ (b, ys) := fun ys e => hb (Prod.mk.inj e).1.symm
    simp [PMF.map_apply, h]

theorem experiment_finite (μ : PMF ι) (q : ι → PMF (List α)) (hμ : μ.support.Finite)
    (hq : ∀ a, (q a).support.Finite) : (experiment μ q).support.Finite := by
  rw [experiment, PMF.support_bind]
  refine hμ.biUnion fun a _ => ?_
  rw [PMF.support_map]
  exact (hq a).image _

theorem experiment_mono (μ ν : PMF ι) (q p : ι → PMF (List α))
    (hμ : μ.support ⊆ ν.support) (hq : ∀ a, (q a).support ⊆ (p a).support) :
    (experiment μ q).support ⊆ (experiment ν p).support := by
  intro x hx
  simp only [experiment, PMF.support_bind, PMF.support_map, Set.mem_iUnion] at hx ⊢
  obtain ⟨a, ha, h⟩ := hx
  exact ⟨a, hμ ha, Set.image_mono (hq a) h⟩

/-- Merge branches with the same observed first output. There is no
function from outputs to hidden states in the assumptions. The reference
law of the tail depends only on the observation. On each fibre, `observed_moment_le`
uses Jensen's inequality for x ↦ x^β before summing over the observations. -/
theorem conditional_moment_le {β : ℝ} (hβ : 1 < β) (μ ν : PMF ι) (visible : ι → α)
    (q : ι → PMF (List α)) (p : α → PMF (List α))
    (hμ : μ.support.Finite) (hq : ∀ a, (q a).support.Finite)
    (hac : μ.support ⊆ ν.support) (htail : ∀ a, (q a).support ⊆ (p (visible a)).support) :
    likMoment β
      (dens (μ.bind fun a => (q a).map (List.cons (visible a))))
      (dens ((ν.map visible).bind fun z => (p z).map (List.cons z))) ≤
    ∑ a ∈ hμ.toFinset, dens μ a ^ β * dens ν a ^ (1 - β) *
        likMoment β (dens (q a)) (dens (p (visible a))) := by
  classical
  let f : ι × List α → List α := fun x => visible x.1 :: x.2
  let Q := experiment μ q
  let P := experiment ν (p ∘ visible)
  have hQ : Q.map f = μ.bind fun a => (q a).map (List.cons (visible a)) := by
    simp only [Q, experiment, PMF.map_bind, PMF.map_comp]
    rfl
  have hP : P.map f = (ν.map visible).bind fun z => (p z).map (List.cons z) := by
    simp only [P, experiment, PMF.map_bind, PMF.map_comp, PMF.bind_map]
    rfl
  have hQP : Q.support ⊆ P.support := experiment_mono _ _ _ _ hac htail
  have hfin : Q.support.Finite := experiment_finite μ q hμ hq
  have hβ0 : β ≠ 0 := by linarith
  have hs : Summable fun x => dens Q x ^ β * dens P x ^ (1 - β) := by
    refine summable_of_ne_finset_zero (s := hfin.toFinset) fun x hx => ?_
    have hz := (PMF.apply_eq_zero_iff Q x).2 (mt hfin.mem_toFinset.mpr hx)
    simp [dens, hz, Real.zero_rpow hβ0]
  rw [← hQ, ← hP]
  apply (observed_moment_le hβ f Q P hfin hQP).trans
  apply le_of_eq
  unfold likMoment
  rw [hs.tsum_prod, tsum_eq_sum (s := hμ.toFinset)]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun xs => ?_
    dsimp only [Q, P, Function.comp_apply]
    rw [experiment_dens, experiment_dens, Function.comp_apply,
      Real.mul_rpow ((dens_isProb μ).nonneg a) ((dens_isProb (q a)).nonneg xs),
      Real.mul_rpow ((dens_isProb ν).nonneg a) ((dens_isProb (p (visible a))).nonneg xs)]
    ring
  · intro a ha
    have h0 : dens μ a = 0 := by
      have hz := (PMF.apply_eq_zero_iff μ a).2 (mt hμ.mem_toFinset.mpr ha)
      simp [dens, hz]
    simp [Q, experiment_dens, h0, Real.zero_rpow hβ0]

end FalconQ64.Math.ReserveMixture
