/-
Kernel evaluation of the two table entries for both accepted degrees.
Rational targets are the dyadic lower approximations to the printed
real powers, justified separately by Cert.Online.targets_le.
-/
import FalconQ64.Math.FullExpansionLevelCircuit

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level.Bounds

open FalconQ64.Cert.Online
open FalconQ64.Cert.Online.Box (frac)
open FalconQ64.Cert.Online.BoxCircuit (u tau)

noncomputable section


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem table512 : table 512 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem table1024 : table 1024 9 = true := by decide +kernel

end

end FalconQ64.Math.FullExpansion.Level.Bounds
