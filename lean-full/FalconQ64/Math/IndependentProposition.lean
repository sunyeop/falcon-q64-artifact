/-
Proposition 2, including any signed Q64 center, the exact 80-bit input space,
both inclusive intervals for the width word and both strict limits in nats.
-/
import FalconQ64.Math.IndependentLeafGrid
import FalconQ64.Math.FullLeafIndependent
import FalconQ64.Math.FullTransferCandidate

set_option autoImplicit false

namespace FalconQ64.Math.IndependentLeafAlgorithm

open FalconQ64.Spec
open FalconQ64.Math.CandidateDist (gaussPMF)
open FalconQ64.Math.FullLeaf (betaN delta)

section
variable (deg : Degree) (w : ℕ) (c : ℤ) (hw₁ : (isigmaBounds deg).1 ≤ w)
  (hw₂ : w ≤ (isigmaBounds deg).2)
include hw₁ hw₂

/-- Translation keeps likelihood moments exactly, including for negative c.
The strict independent one-draw bound therefore holds at any signed center. -/
theorem proposition_two :
    renyiNatPMF (betaN deg : ℝ) (inputLaw deg w c)
      (gaussPMF ((c : ℝ) / 2 ^ 64) ((w : ℝ) / 2 ^ 64)) < delta deg := by
  have hw := (DirectBlockMoment.isigmaBounds_pos deg).trans_le hw₁
  have hβ : (betaN deg : ℝ) ≠ 0 := by cases deg <;> norm_num [betaN]
  have hi : Function.Injective (fun z : ℤ => intPart c + z) := fun _ _ h => add_left_cancel h
  rw [inputLaw_eq deg w c (hw₂.trans_lt (by cases deg <;> decide)),
    FullTransfer.shifted_gauss c w (by positivity)]
  exact (renyiNatPMF_map_injective hi hβ (IndependentGroup.K deg (w, fraction c))
    (DirectBlockMoment.gaussAt (w, fraction c))).trans_lt
    (FullLeafIndependent.divergence_lt deg w (fraction c) hw₁ hw₂ (fraction_lt c))

end

theorem proposition_two_512 (w : ℕ) (c : ℤ)
    (hw₁ : 10545473239735499730 ≤ w) (hw₂ : w ≤ 14436202808370926194) :
    renyiNatPMF 2680 (inputLaw .n512 w c)
      (gaussPMF ((c : ℝ) / 2 ^ 64) ((w : ℝ) / 2 ^ 64)) < 9 / 2 ^ 81 := by
  have hb : (betaN .n512 : ℝ) = 2680 := by norm_num [betaN]
  have hd : delta .n512 = 9 / 2 ^ 81 := by norm_num [delta]
  rw [← hb, ← hd]
  exact proposition_two .n512 w c hw₁ hw₂

theorem proposition_two_1024 (w : ℕ) (c : ℤ)
    (hw₁ : 10379392415608314711 ≤ w) (hw₂ : w ≤ 14208846822994440428) :
    renyiNatPMF 3840 (inputLaw .n1024 w c)
      (gaussPMF ((c : ℝ) / 2 ^ 64) ((w : ℝ) / 2 ^ 64)) < 1 / 2 ^ 78 := by
  have hb : (betaN .n1024 : ℝ) = 3840 := by norm_num [betaN]
  have hd : delta .n1024 = 1 / 2 ^ 78 := by norm_num [delta]
  rw [← hb, ← hd]
  exact proposition_two .n1024 w c hw₁ hw₂

end FalconQ64.Math.IndependentLeafAlgorithm
