/-
Appendix D.7 on the tree and draw operation used by this extraction.
The bound on the distance from the center comes from the active draw,
including the shared sampler's behavior after reserve exhaustion.
-/
import FalconQ64.Math.FullExpansionLevelDrive
import FalconQ64.Math.FullExpansionLevelSetup
import FalconQ64.Spec.WalkSampler

set_option autoImplicit false

namespace FalconQ64.Refine

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.WalkSampler
open FalconQ64.Spec.DirectSigner (directCodeTables)
open FalconQ64.Math.FullExpansion.Level (Machine Agreement DrawBound setup_context root_q16)
open FalconQ64.Math.WordRange (setup_slope setup_node)

variable {xof : Expand.Xof} {tabs : Expand.Tables} {P : ℕ → ℤ} {compact : Bool}
  {n : ℕ} {raw : List ℕ} {f g F G : KeyDomain.Poly n} {h : Fin n → ℕ}
  {et : Storage.ExpandedKey}

/-- The active profile is selected by definitional equality in Lean. -/
theorem FullExpansion.active_draw_bound (deg : Degree) (leaves : List ℕ) :
    DrawBound (directDraw deg leaves) := by
  solve_by_elim only [Math.FullExpansion.Level.shared_draw deg leaves,
    Math.FullExpansion.Level.independent_draw deg leaves]

/-- Recover the data for the level recurrences and the local raw word
bounds from the same key setup as the translated signing code. -/
theorem FullExpansion.setup_machine {S : Tables}
    (hS : Math.SignerSetup xof tabs P S compact raw f g F G h et) :
    Machine S et f g F G := by
  have hin := hS.guarantee.in_range
  exact ⟨setup_context hS, hin, by have := hin.1; omega, hS.slope_words,
    setup_slope hS, setup_node hS, root_q16 hin⟩

/-- The level proof follows the actual sampler state and tape. Its
`Agreement` includes the raw bound, the machine run and every leaf's
masked integer write and unmasked feedback. -/
theorem DirectWalk.direct_drive_levels
    (hS : Math.SignerSetup xof tabs P directCodeTables compact raw f g F G h et)
    (tg : Target) (htg : ∀ j, |tg.a0 j| ≤ 6144 ∧ |tg.a1 j| ≤ 6144)
    (tape : List ℕ) (out : WalkOut ℤ) (zs : List ℤ) (s' : DirectState)
    (hdrive : drive (fxArith directCodeTables et) et.n tg
      (directDraw (Storage.degreeOf et.logn) et.leaves) (directStart tape) = .ok out zs s') :
    Agreement directCodeTables et et.n tg
      (directDraw (Storage.degreeOf et.logn) et.leaves) (directStart tape) s' out zs := by
  have m := FullExpansion.setup_machine hS
  rw [m.ctx.cert.factors.degree]
  exact m.drive (tg := tg) htg (FullExpansion.active_draw_bound _ _) hdrive

end FalconQ64.Refine
