/-
The independent sampler satisfies the analytic leaf hypotheses with
the exact byte-level kernel and the common Q64 endpoint bounds.
-/
import FalconQ64.Math.IndependentCellRounding
import FalconQ64.Math.DirectEndpoint

set_option autoImplicit false

namespace FalconQ64.Math.IndependentCellApprox

open FalconQ64.Spec FalconQ64.Spec.IndependentGroup FalconQ64.Spec.PathDist
open FalconQ64.Math.DirectCellMass (centreOf)

/-- The full-paper 80-bit leaf hypotheses hold for the byte-level kernel,
for every admitted isigma word and every fractional center. -/
theorem distribution (deg : Degree) (w C : ℕ) (hw1 : (isigmaBounds deg).1 ≤ w)
    (hw2 : w ≤ (isigmaBounds deg).2) (hC : C < 2 ^ 64) :
    FullLeaf.Distribution 80 ((C : ℝ) / 2 ^ 64) ((w : ℝ) / 2 ^ 64)
      (centreOf C) (dens (K deg (w, C))) :=
  distribution_of_endpoints deg w C (hw2.trans_lt (by cases deg <;> decide)) hC
    (DirectEndpoint.endpointFits_of_admitted deg w C hw1 hw2 hC)
    (DirectEndpoint.wz_cellApprox deg w C hw1 hw2 hC)

end FalconQ64.Math.IndependentCellApprox
