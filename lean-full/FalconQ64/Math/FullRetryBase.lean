/-
Full paper b4413e1, Proposition 3. The fixed-point sampler enters via its
candidate path law at a target. The public hash test receives 4n bytes.
-/
import FalconQ64.Math.QueryHash

set_option autoImplicit false

namespace FalconQ64.Math.FullRetry

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (saltLen)
open FalconQ64.Spec.SignAttempt (SignTarget candidateMap)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Math.QueryRetry

variable {n : ℕ}

/-- The public outcome map applied to one fixed-point traversal. -/
noncomputable def attempt (k : ForgeryBound.ReturnedKey n)
    (Q : Target → PMF (List ℤ)) (st : SignTarget) : PMF CandidateOutcome :=
  (Q st.tg).map (candidateMap k.S k.t st)

/-- The one-query PRF hypothesis of equation `eq:target-prf`. The test is
specific to the actual sampler and cannot use the salt in its input. -/
def OneQueryBound (k : ForgeryBound.ReturnedKey n) (Q : Target → PMF (List ℤ))
    (X : List ℕ → ℕ → ℕ) (M : List ℕ) : Prop :=
  let test := testProb (attempt k Q) (Decoder.fromBytes n (QueryHash.testTarget k))
  |test ((streamDist saltLen).map (QueryHash.challenge n X M)) -
     test (streamDist (4*n))| ≤ 1 / 2^16

end FalconQ64.Math.FullRetry
