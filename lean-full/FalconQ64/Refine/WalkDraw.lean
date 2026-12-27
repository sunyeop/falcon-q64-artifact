/-
The shared-reserve leaf refinement has the exact state carried by the
common walk proof, including the counter after the last reserve word.
-/
import FalconQ64.Refine.DirectWalkLeaf
import FalconQ64.Refine.DirectGroup

namespace FalconQ64.Refine.WalkDraw

theorem pairDrawSpec_holds : DirectWalkLeaf.pairDrawSpec :=
  DirectGroup.leafgroup_draw_spec_holds

end FalconQ64.Refine.WalkDraw
