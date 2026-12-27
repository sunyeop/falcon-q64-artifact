/-
`direct_walk_refines_supported` without hypotheses: `DirectWalk.BufferSpecs` is instantiated with the
hypothesis-free theorems of `Refine.FixedBuffersInst` (`split_into_ok`, `split_body_ok`,
`merge_corrected_ok`, `merge_body_ok`, `correct_ok`, `correct_body_ok`; tables
`FixedLimb.codeTables`, which is `Spec.DirectSigner.directCodeTables` by `rfl`), and the leaf draw
statement `pairDrawSpec` with the theorem for the selected sampler.
-/
import FalconQ64.Refine.DirectWalk
import FalconQ64.Refine.FixedBuffersInst
import FalconQ64.Refine.WalkDraw

namespace FalconQ64.Refine.DirectWalkInst
open FalconQ64.Spec.DirectSigner (directCodeTables)
open FalconQ64.Spec.WalkSampler (direct_walk_refines_supported)

/-- The buffer statements of `Refine.FixedBuffersInst`, for the tables of the code. -/
theorem bufferSpecs : DirectWalk.BufferSpecs directCodeTables where
  split_into := FixedBuffers.split_into_ok
  split_body := FixedBuffers.split_body_ok
  merge_corrected := FixedBuffers.merge_corrected_ok
  merge_body := FixedBuffers.merge_body_ok
  correct := FixedBuffers.correct_ok
  correct_body := FixedBuffers.correct_body_ok

/-- The translated recursive function returns the specified machine
result at every reachable positive level. Its leaf and buffer obligations
are the concrete theorems of the selected extraction. -/
theorem walk_all_holds (key : falcon_scalar.signing.SigningKey)
    (et : Spec.Storage.ExpandedKey) (hkey : Spec.DirectSigner.KeyView key et)
    (hin : Spec.Storage.InRange et) (res : ℕ → ℤ) :
    ∀ k, DirectWalk.WalkSpecAt WalkDraw.pairDrawSpec_holds directCodeTables key et res (k + 1) :=
  DirectWalk.walk_all WalkDraw.pairDrawSpec_holds directCodeTables bufferSpecs key et hkey hin res

/-- **`direct_walk_refines_supported`**, without hypotheses. -/
theorem direct_walk_refines_supported_holds : direct_walk_refines_supported :=
  DirectWalk.direct_walk_refines_supported_of WalkDraw.pairDrawSpec_holds bufferSpecs

end FalconQ64.Refine.DirectWalkInst
