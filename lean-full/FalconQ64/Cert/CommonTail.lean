import FalconQ64.Math.CandidateNumbers

/-! Constants of the common omitted-support bound used by `Cert.DirectTreeBound`: the center
displacement allowance `η = 2^-18` and the Box `near` of the first omitted distance `20 - η`. At
the reciprocal standard deviation of the order `γ` the second omitted endpoint has at most 1/16 of the first endpoint's
weight and each tail decreases by a factor of at least 512, so the resulting bound `τ` serves
every tilt, including the reference transition at zero. -/

namespace FalconQ64.Cert.CommonTail

open FalconQ64.Spec FalconQ64.Math FalconQ64.Math.Adaptive FalconQ64.Math.CandidateDist
open FalconQ64.Cert.Online (Box boxScale)
open FalconQ64.Cert.Budget (Data)
open FalconQ64.Cert.Budget.Eval
open FalconQ64.Cert.Budget.BoxL

noncomputable section

set_option maxRecDepth 10000

def η : ℝ := 1/2^18
def near := Box.frac (20*2^18-1) (2^18)

end

end FalconQ64.Cert.CommonTail
