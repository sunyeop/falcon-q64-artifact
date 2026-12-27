/-
Reconstruction exception, main.tex b4413e1, sec:output-map-coupling and
check80.py check_reconstruction. The exponent is rounded down to two
decimal places. The lower witness concerns the analytic upper bound only.
-/
import FalconQ64.Math.IntegerReference
import FalconQ64.Math.FullReconstruction
import FalconQ64.Spec.DirectModel

set_option autoImplicit false

namespace FalconQ64.Math.FullGaussian

open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Spec.PathDist (prob)
open FalconQ64.Spec.Walk (histVec)
open FalconQ64.Spec.DirectSigner (NoReconException)
open FalconQ64.Math.CandidateDist (distP)
open FalconQ64.Math.GateEvents (a0Of a1Of targetOf bad epsTable)
open FalconQ64.Math.IntegerReference (distP_bad_le_expr)
noncomputable section

/-- The sign convention of the earlier reconstruction has no effect on
the exceptional event. A path is good precisely when both the sampled
integers and the coordinates of (b-z)B are below their own thresholds. -/
theorem nonexceptional_iff {n : ℕ} (f g F G : Poly n) (c : Fin n → Fin 12289)
    (zs : List ℤ) :
    let X := FullReconstruction.point f g F G (a0Of F c) (a1Of f c)
      (histVec n zs).1 (histVec n zs).2
    zs ∉ bad f g F G c ↔ NoReconException n zs ∧
      (∀ i, |X.1 i| < 6145 ∧ |X.2 i| < 6145) :=
  FullReconstruction.regular_iff f g F G _ _ _ _

/-- Every key in the mathematical domain and every hashed point.
The event includes coordinates of both the sampled path and the signature. -/
theorem ideal_exception {n : ℕ} {f g F G : Poly n} (hk : KeyCond n f g F G)
    (c : Fin n → Fin 12289) :
    prob (distP f g F G (targetOf f F c)) (bad f g F G c) ≤ exceptionBound n ∧
      exceptionBound n < (2:ℝ)^(-exceptionExponent n) ∧
      (2:ℝ)^(-exceptionExponent n) < epsTable n :=
  ⟨(distP_bad_le_expr f g F G hk c).trans (projected_exception n hk.deg),
    (exception_rounding n hk.deg).2.2⟩

end

end FalconQ64.Math.FullGaussian
