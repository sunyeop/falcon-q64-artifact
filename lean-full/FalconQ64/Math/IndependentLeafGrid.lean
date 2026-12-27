/-
Paper grid law on all integer centers. Each interval's capacity holds for the
actual signed integer weight, including zero and the full interval length.
-/
import FalconQ64.Math.IndependentLeafAlgorithm

set_option autoImplicit false

namespace FalconQ64.Math.IndependentLeafAlgorithm

open FalconQ64.Spec FalconQ64.Spec.PathDist FalconQ64.Spec.IndependentGroup
open FalconQ64.Cert.DirectDecoder (starts_last starts_small starts_lt_succ)
open FalconQ64.Math.IndependentCellMass (start80 cellW80)
open FalconQ64.Math.DirectCellMass (centreOf cellOut EndpointFits)
open FalconQ64.Math.DirectLeafMoment (cells mem_cells leafSupport leafSupport_eq m_notMem_cells)

/-- Size of an interval in units of one packed input. -/
def capacity80 (deg : Degree) (j : ℕ) : ℕ := start80 deg (j + 1) - start80 deg j

theorem capacity80_sum (deg : Degree) :
    (∑ j ∈ Finset.range 36, capacity80 deg j) = 2 ^ 80 := by
  have hsum : ∀ k ≤ 36, (∑ j ∈ Finset.range k, capacity80 deg j) = start80 deg k := by
    intro k hk
    induction k with
    | zero => simp [start80, starts_small deg 0 (by decide)]
    | succ j ih =>
      rw [Finset.sum_range_succ, ih (by omega), capacity80]
      exact Nat.add_sub_of_le (Nat.mul_le_mul_left _ (starts_lt_succ deg j hk).le)
  rw [hsum 36 le_rfl, start80, starts_last]
  norm_num

theorem shift_density (deg : Degree) (w : ℕ) (c z : ℤ) (hw : w < 2 ^ 64) :
    dens (inputLaw deg w c) (intPart c + z) = dens (K deg (w, fraction c)) z := by
  rw [inputLaw_eq deg w c hw]
  exact dens_map_injective (f := fun y => intPart c + y) (fun _ _ h => add_left_cancel h) _ _

theorem neighbor_of_mem (c z : ℤ) (hz : z ∈ cells (nearest c)) :
    ∃ j < 36, neighbor c j = z := by
  rw [nearest_eq, mem_cells] at hz
  obtain ⟨hj, hjz⟩ := DirectCellMass.cellIdx_spec _ (fraction_lt c) (z - intPart c)
    (by omega) (by omega) (by omega)
  exact ⟨_, hj, by rw [neighbor_eq, hjz]; omega⟩

theorem outside (deg : Degree) (w : ℕ) (c : ℤ) (hw : w < 2 ^ 64) (z : ℤ)
    (hz : z ∉ leafSupport (nearest c)) : dens (inputLaw deg w c) z = 0 := by
  have ht := shift_density deg w c (z - intPart c) hw
  rw [show intPart c + (z - intPart c) = z by omega] at ht
  rw [ht]
  apply IndependentCellApprox.support _ _ _ (fraction_lt c)
  rw [nearest_eq, leafSupport, Finset.mem_Icc] at hz
  rw [leafSupport, Finset.mem_Icc]
  omega

section WithFit

variable (deg : Degree) (w : ℕ) (c : ℤ) (hw : w < 2 ^ 64)
  (hf : EndpointFits deg w (fraction c))

include hw hf

theorem capacity80_fit (j : ℕ) (hj : j < 36) :
    weight16 w c (neighbor c j) ≤ capacity80 deg j := by
  have h := (IndependentCellMass.fits80 deg w (fraction c) j hj hw hf).1
  rw [weight16_eq w c j hj hw, capacity80]
  omega

theorem packed_hit (j : ℕ) (hj : j < 36) (u : Fin (2 ^ 80)) :
    draw80 deg w c u = neighbor c j ↔
      start80 deg j ≤ u.val ∧ u.val < start80 deg j + weight16 w c (neighbor c j) := by
  obtain ⟨x, rfl⟩ := pack80.surjective u
  rw [draw80_pack deg w c x hw, weight16_eq w c j hj hw, neighbor_eq, add_right_inj]
  exact IndependentCellMass.packed_iff deg w _ j x (fraction_lt c) hj hw hf

theorem neighbor_mass (j : ℕ) (hj : j < 36) :
    dens (inputLaw deg w c) (neighbor c j) = (weight16 w c (neighbor c j) : ℝ) / 2 ^ 80 := by
  rw [weight16_eq w c j hj hw, neighbor_eq, shift_density deg w c _ hw]
  exact IndependentCellMass.mass_idx deg w _ j (fraction_lt c) hj hw hf

theorem grid_of_fit :
    (∀ z ∈ cells (nearest c), dens (inputLaw deg w c) z = (weight16 w c z : ℝ) / 2 ^ 80) ∧
    dens (inputLaw deg w c) (nearest c) =
      1 - ∑ z ∈ cells (nearest c), (weight16 w c z : ℝ) / 2 ^ 80 ∧
    ∀ z ∉ leafSupport (nearest c), dens (inputLaw deg w c) z = 0 := by
  have hm : ∀ z ∈ cells (nearest c),
      dens (inputLaw deg w c) z = (weight16 w c z : ℝ) / 2 ^ 80 := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := neighbor_of_mem c z hz
    exact neighbor_mass deg w c hw hf j hj
  refine ⟨hm, ?_, outside deg w c hw⟩
  have hs : (∑ z ∈ leafSupport (nearest c), dens (inputLaw deg w c) z) = 1 := by
    rw [← (Math.dens_isProb (inputLaw deg w c)).tsum_one,
      tsum_eq_sum (s := leafSupport _) (outside deg w c hw)]
  rw [leafSupport_eq, Finset.sum_insert (m_notMem_cells _), Finset.sum_congr rfl hm] at hs
  exact eq_sub_of_add_eq hs

end WithFit

open FalconQ64.Math.CandidateDist (gaussPMF)

section
variable (deg : Degree) (w : ℕ) (c : ℤ) (hw₁ : (isigmaBounds deg).1 ≤ w)
  (hw₂ : w ≤ (isigmaBounds deg).2)
include hw₁ hw₂

/-- The actual weights fit in the 36 intervals at either admitted width. -/
theorem weights_fit (j : ℕ) (hj : j < 36) :
    weight16 w c (neighbor c j) ≤ capacity80 deg j :=
  capacity80_fit deg w c (hw₂.trans_lt (by cases deg <;> decide))
    (DirectEndpoint.endpointFits_of_admitted deg w _ hw₁ hw₂ (fraction_lt c)) j hj

/-- Equation gridlaw, with the mass at the rounded center and the zero tail. -/
theorem gridLaw :
    (∀ z ∈ cells (nearest c), dens (inputLaw deg w c) z = (weight16 w c z : ℝ) / 2 ^ 80) ∧
    dens (inputLaw deg w c) (nearest c) =
      1 - ∑ z ∈ cells (nearest c), (weight16 w c z : ℝ) / 2 ^ 80 ∧
    ∀ z ∉ leafSupport (nearest c), dens (inputLaw deg w c) z = 0 :=
  grid_of_fit deg w c (hw₂.trans_lt (by cases deg <;> decide))
    (DirectEndpoint.endpointFits_of_admitted deg w _ hw₁ hw₂ (fraction_lt c))

omit hw₂ in
/-- The Gaussian reference assigns positive mass to every integer. -/
theorem reference_positive (z : ℤ) :
    z ∈ (gaussPMF ((c : ℝ) / 2 ^ 64) ((w : ℝ) / 2 ^ 64)).support := by
  have hw := (DirectBlockMoment.isigmaBounds_pos deg).trans_le hw₁
  exact CandidateDist.k4_gaussPMF_support _ _ (by positivity) z

end

end FalconQ64.Math.IndependentLeafAlgorithm
