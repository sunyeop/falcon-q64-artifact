/-
Full-paper Proposition 2 instantiated with the independent 80-bit input
kernel. The joint draw of prefix and suffix uses the uniform input law
of Spec.IndependentGroup, and the Gaussian reference ranges over ℤ.
-/
import FalconQ64.Math.IndependentCellApprox
import FalconQ64.Math.FullLeafMoment

set_option autoImplicit false

namespace FalconQ64.Math.FullLeafIndependent

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Math.FullLeaf
open FalconQ64.Cert.DirectMoment (v_lo v_hi w_pos centre_near dens_gaussAt)

section
variable (deg : Degree) (w C : ℕ) (hw1 : (isigmaBounds deg).1 ≤ w)
  (hw2 : w ≤ (isigmaBounds deg).2) (hC : C < 2 ^ 64)
include hw1 hw2 hC

theorem moment :
    likMoment (betaN deg : ℝ) (dens (IndependentGroup.K deg (w, C)))
      (dens (DirectBlockMoment.gaussAt (w, C))) <
      1 + ((betaN deg : ℝ) - 1) * delta deg := by
  rw [dens_gaussAt (w, C) (w_pos deg w hw1 hw2)]
  exact independent_moment deg (v_lo deg w hw1 hw2) (v_hi deg w hw1 hw2)
    (centre_near C hC) (IndependentCellApprox.distribution deg w C hw1 hw2 hC)

theorem divergence_lt :
    renyiNatPMF (betaN deg : ℝ) (IndependentGroup.K deg (w, C))
      (DirectBlockMoment.gaussAt (w, C)) < delta deg := by
  unfold renyiNatPMF
  rw [dens_gaussAt (w, C) (w_pos deg w hw1 hw2)]
  exact independent_divergence deg (v_lo deg w hw1 hw2) (v_hi deg w hw1 hw2)
    (centre_near C hC) (IndependentCellApprox.distribution deg w C hw1 hw2 hC)

theorem divergence :
    renyiNatPMF (betaN deg : ℝ) (IndependentGroup.K deg (w, C))
      (DirectBlockMoment.gaussAt (w, C)) ≤ delta deg :=
  (divergence_lt deg w C hw1 hw2 hC).le

end
end FalconQ64.Math.FullLeafIndependent
