/-
The traversal of Algorithm `alg:sign` (the `Traverse` step) as a sequential kernel distribution.

Paper: `signing.tex` Algorithm `alg:sign` (the `Traverse` step) and §"Computing the Gaussian centers from earlier samples" (every leaf draws an
integer from a distribution that depends on the visited center and the stored leaf standard deviation);
`distribution.tex` §`sec:direct-transfer` (the path distributions `V_1` and `P` are distributions of this traversal
with different leaf distributions).

`walkKernel A n tg λ` is the prefix kernel: draw from `λ slot c` at the slot and center of the
next step, the center computed by the fixed-history traversal on the prefix; its `seqDist` is a
distribution on histories of length `2n` (`Math.CandidateDist.distP`, `Spec.DirectSigner.distV1`).
Nothing here imports Generated, Math or Refine.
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
