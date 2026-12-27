/-
Full paper b4413e1, Proposition 3 with independent 80-bit draws.
-/
import FalconQ64.Math.FullRetry
import FalconQ64.Math.FullTransferIndependent

set_option autoImplicit false

namespace FalconQ64.Math.FullRetry

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (saltAtt)
open FalconQ64.Spec.IndependentSigner (distQd attQd)
open FalconQ64.Math.QueryHash (context Terminates)
open FalconQ64.Math.IntegerReference (attInt)

variable {n : ℕ}

/-- The sampler-specific bound holds for every target. -/
theorem independent_comparison (k : ForgeryBound.ReturnedKey n) :
    SamplerComparison k (distQd k.S k.t) :=
  FullTransfer.candidate_independent_V k.setup

/-- All the per-call conclusions of Proposition 3. The only remaining hash
premises are termination and the single 4n-byte test for this sampler. -/
theorem independent_signing_success (k : ForgeryBound.ReturnedKey n)
    (X : List ℕ → ℕ → ℕ) (M : List ℕ) (ht : Terminates k X M)
    (hp : OneQueryBound k (distQd k.S k.t) X M) :
    SigningSuccess n
      (saltAtt (attInt k.S k.t k.f k.g k.F k.G) (context k X M))
      (saltAtt (attQd k.S k.t) (context k X M)) :=
  signing_success k _ (independent_comparison k) X M ht hp

end FalconQ64.Math.FullRetry
