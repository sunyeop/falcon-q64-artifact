/-
Candidate evaluator for the active Rust feature. This is a name selection
only. The proof of the byte-to-path correspondence is in IndependentCandidate.
-/
import FalconQ64.Math.IndependentCandidate

namespace FalconQ64.Refine.ProfileCandidate

export FalconQ64.Math.IndependentCandidate (directStreamAttempt_eval evalCandidate attemptOut
  directStreamAttempt_path candPath candPath_dist attemptOut_dist)
export FalconQ64.Math.DirectCandidate (attemptOutcome)

end FalconQ64.Refine.ProfileCandidate
