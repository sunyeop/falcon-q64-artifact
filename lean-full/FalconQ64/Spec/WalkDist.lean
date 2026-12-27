/-
Path distributions for the traversal in Algorithm `alg:sign`.

At each step `walkKernel A n tg λ` determines a slot and center from
the preceding integers, then applies the leaf law `λ slot c`. Its
`seqDist` is a distribution on histories of length `2n`. The ideal
law `Math.CandidateDist.distP` and the earlier finite-offset law
`Spec.DirectSigner.distV1` both use this construction.
-/
import FalconQ64.Spec.Walk
import FalconQ64.Spec.Stream
import FalconQ64.Spec.PathDist
import Mathlib.Probability.ProbabilityMassFunction.Monad

set_option autoImplicit false

namespace FalconQ64.Spec.WalkDist

open FalconQ64.Spec FalconQ64.Spec.Walk

/-! ## The traversal as a sequential kernel distribution (`Spec.PathDist`) -/

/-- The prefix kernel of the traversal: after the draws `pre` (traversal order), the next draw
follows the leaf distribution `λ slot c` at the stored slot `stepSlot n |pre|` and at the center of step
`|pre|` of the fixed-history traversal on `pre` (padded with zeros; the center of step `i` depends
on `z_{<i}` only, `Math.Walk.walk_center_prefix`). -/
noncomputable def walkKernel {α : Type} (A : Arith α) (n : ℕ) (tg : Target) (lam : ℕ → α → PMF ℤ) :
    PathDist.Kernel ℤ :=
  fun pre => lam (stepSlot n pre.length)
    (((walk A n tg (fun j => pre.getD j 0)).centers n).getD pre.length A.zero)

end FalconQ64.Spec.WalkDist
