/-
The shared sampler returns the central integer on a tie after depletion.
Each neighbor transfers exactly its low cutoff divided by 2^84. The
central mass increase is the sum of these transfers.
-/
import FalconQ64.Math.FullLeafShared

set_option autoImplicit false

namespace FalconQ64.Math.FullLeafDepletion

open FalconQ64.Spec FalconQ64.Spec.PathDist
open DirectBlockMoment DirectLeafMoment
open DirectCellMass (Wz cellEnd cellIdx endpoint_lo_lt)
open FalconQ64.Cert.DirectMoment (CellMasses centreInt centre_near v_lo v_hi
  leafDist_of outDist_centre)

def low (w C : ℕ) (z : ℤ) : ℕ := (cellEnd w C (cellIdx C z)).2

theorem low_lt (w C : ℕ) (z : ℤ) : low w C z < 2 ^ 64 := endpoint_lo_lt _ _ _

theorem div_high (w C : ℕ) (z : ℤ) :
    Wz w C z / 2 ^ 64 = (cellEnd w C (cellIdx C z)).1 := by
  change (2 ^ 64 * (cellEnd w C (cellIdx C z)).1 + low w C z) / 2 ^ 64 = _
  have h := low_lt w C z
  omega

private theorem shift_arith (w C : ℕ) (z : ℤ) :
    (Wz w C z : ℝ) / 2 ^ 84 - ((Wz w C z / 2 ^ 64 : ℕ) : ℝ) / 2 ^ 20 =
      (low w C z : ℝ) / 2 ^ 84 := by
  rw [div_high]
  unfold Wz DirectCellMass.cellW low
  push_cast
  ring

section
variable (deg : Degree) (w C : ℕ) (hw1 : (isigmaBounds deg).1 ≤ w)
  (hw2 : w ≤ (isigmaBounds deg).2) (hC : C < 2 ^ 64)
include hw1 hw2 hC

private theorem masses : CellMasses deg (w,C) (Wz w C) :=
  DirectBlockTarget.cellMasses_of_fits deg w C hC
    (DirectEndpoint.endpointFits_of_admitted deg w C hw1 hw2 hC)
    (DirectEndpoint.wz_cellApprox deg w C hw1 hw2 hC)

/-- The low 64 bits determine the entire loss at this neighbor.
This includes a zero low cutoff, even though equality still counts as
a request in that case. -/
theorem neighbor (r : ℕ) (z : ℤ) (hz : z ∈ cells (centreInt C)) :
    dens (outDist deg (w,C) (r + 1)) z - dens (outDist deg (w,C) 0) z =
      (low w C z : ℝ) / 2 ^ 84 := by
  have hW := masses deg w C hw1 hw2 hC
  rw [outDist_succ, hW.active z hz, hW.exhausted z hz]
  exact shift_arith _ _ _

theorem center (r : ℕ) :
    dens (outDist deg (w,C) 0) (centreInt C) -
      dens (outDist deg (w,C) (r + 1)) (centreInt C) =
      ∑ z ∈ cells (centreInt C), (low w C z : ℝ) / 2 ^ 84 := by
  rw [outDist_centre deg (w,C) hC 0, outDist_centre deg (w,C) hC (r+1),
    sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (neighbor deg w C hw1 hw2 hC r)

theorem center_bounds (r : ℕ) :
    let increase := dens (outDist deg (w,C) 0) (centreInt C) -
      dens (outDist deg (w,C) (r + 1)) (centreInt C)
    0 ≤ increase ∧ increase ≤ 22 / 2 ^ 20 := by
  dsimp only
  constructor
  · rw [center deg w C hw1 hw2 hC r]
    exact Finset.sum_nonneg fun _ _ => by positivity
  · have hW := masses deg w C hw1 hw2 hC
    rw [outDist_succ, outDist_centre deg (w,C) hC 0, outDist_centre deg (w,C) hC 1,
      sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
    exact FalconQ64.Cert.FullMomentFar.moved deg (v_lo deg w hw1 hw2) (v_hi deg w hw1 hw2)
      (centre_near C hC) (leafDist_of deg (w,C) hC hW) (fun _ => ENNReal.toReal_nonneg)
      (fun z hz => (FullLeafShared.thinning hW z hz).2)

end
end FalconQ64.Math.FullLeafDepletion
