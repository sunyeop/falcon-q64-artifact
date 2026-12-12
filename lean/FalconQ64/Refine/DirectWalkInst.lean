/-
`direct_walk_refines_supported` without hypotheses: `DirectWalk.BufferSpecs` is instantiated with the
hypothesis-free theorems of `Refine.FixedBuffersInst` (`split_into_ok`, `split_body_ok`,
`merge_corrected_ok`, `merge_body_ok`, `correct_ok`, `correct_body_ok`; tables
`FixedLimb.codeTables`, which is `Spec.DirectSigner.directCodeTables` by `rfl`), and the leaf draw
statement `leafgroup_draw_spec` with `Refine.DirectGroup.leafgroup_draw_spec_holds`.
-/
import FalconQ64.Refine.DirectWalk
import FalconQ64.Refine.FixedBuffersInst
import FalconQ64.Refine.DirectGroup

namespace FalconQ64.Refine.DirectWalkInst
open FalconQ64.Spec.DirectSigner

/-- The buffer statements of `Refine.FixedBuffersInst`, for the tables of the code. -/
theorem bufferSpecs : DirectWalk.BufferSpecs directCodeTables where
  split_into := FixedBuffers.split_into_ok
  split_body := FixedBuffers.split_body_ok
  merge_corrected := FixedBuffers.merge_corrected_ok
  merge_body := FixedBuffers.merge_body_ok
  correct := FixedBuffers.correct_ok
  correct_body := FixedBuffers.correct_body_ok

/-- **`direct_walk_refines_supported`**, without hypotheses. -/
theorem direct_walk_refines_supported_holds : direct_walk_refines_supported :=
  DirectWalk.direct_walk_refines_supported_of DirectGroup.leafgroup_draw_spec_holds bufferSpecs

end FalconQ64.Refine.DirectWalkInst
