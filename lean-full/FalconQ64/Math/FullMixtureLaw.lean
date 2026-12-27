/-
Finite mixtures of two public environments and bounded conditional
probabilities. The endpoints of the mixing interval are included.
-/
import FalconQ64.Math.FullMixture
import FalconQ64.Spec.PathDist

set_option autoImplicit false

namespace FalconQ64.Math.FullMixture

open MeasureTheory Filter
open FalconQ64.Spec.PathDist (prob)

variable {Ω α : Type}

private theorem outer_le (μ : PMF α) (E : Set α) : μ.toOuterMeasure E ≤ 1 := by
  rw [PMF.toOuterMeasure_apply]
  exact (tsum_le_tsum fun x =>
    Set.indicator_le_self' (fun _ _ => zero_le) x).trans (PMF.tsum_coe _).le

/-- Measurability of each event probability suffices for integrability.
No measurable space is required on the set of transcripts. -/
theorem integrable_probability [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (law : Ω → PMF α) (E : Set α)
    (h : AEMeasurable (fun x => prob (law x) E) μ) :
    Integrable (fun x => prob (law x) E) μ := by
  refine Integrable.of_bound h.aestronglyMeasurable 1 (Eventually.of_forall ?_)
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ prob _ _ from ENNReal.toReal_nonneg)]
  simpa [prob] using ENNReal.toReal_mono ENNReal.one_ne_top (outer_le (law x) E)

private noncomputable def coin (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (cond b t (1-t))) (by
    rw [Fintype.sum_bool]
    change ENNReal.ofReal t + ENNReal.ofReal (1-t) = 1
    rw [← ENNReal.ofReal_add ht (sub_nonneg.mpr hu), show t + (1-t) = 1 by ring, ENNReal.ofReal_one])

noncomputable def pair (x y : Ω) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) : PMF Ω :=
  (coin t ht hu).map fun b => cond b y x

theorem pair_support (x y : Ω) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1)
    {z : Ω} (hz : z ∈ (pair x y t ht hu).support) : z = x ∨ z = y := by
  obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem pair_prob (x y : Ω) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1)
    (law : Ω → PMF α) (E : Set α) :
    prob ((pair x y t ht hu).bind law) E =
      (1 - t) * prob (law x) E + t * prob (law y) E := by
  unfold prob pair
  rw [PMF.bind_map, PMF.toOuterMeasure_bind_apply, ENNReal.tsum_toReal_eq]
  · rw [tsum_fintype, Fintype.sum_bool, add_comm]
    simp [coin, PMF.ofFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hu)]
  · intro b
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (outer_le _ _))

end FalconQ64.Math.FullMixture
