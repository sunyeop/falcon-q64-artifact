/-
Use the extracted independent80 leaf call in the common walk proof.
The independent implementation carries no reserve counter, hence the
counter equality in the common postcondition holds by definition.
-/
import FalconQ64.Refine.DirectWalkLeaf
import FalconQ64.Refine.IndependentGroup

namespace FalconQ64.Refine.WalkDraw

theorem pairDrawSpec_holds : DirectWalkLeaf.pairDrawSpec := by
  intro g width centers slot rng tape hlogn hstream hlen hdecoded
  obtain ⟨out, g', rng', hr, ho0, ho1, hb, hgl, hcd, hs⟩ :=
    IndependentGroup.leafgroup_draw_spec_holds g width centers slot rng tape hlogn
      hstream hlen (fun h => (hdecoded h).2)
  exact ⟨out, g', rng', hr, ho0, ho1, hb, rfl, hgl, hcd, hs⟩

end FalconQ64.Refine.WalkDraw
