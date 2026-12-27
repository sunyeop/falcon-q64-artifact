/-
Appendix C.3 at the extracted endpoint, for both Rust feature selections.
The relative bound is on the value before flooring. Recombining the
actual return words costs less than one unit of the selected grid.
-/
import FalconQ64.Refine.DirectGroupCommon
import FalconQ64.Math.DirectEndpoint

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.DirectGroup
open falcon_scalar FalconQ64.Spec.DirectGroup
open FalconQ64.Math.DirectEndpoint FalconQ64.Math.DirectCellMass

/-- The bit count comes from this build of the extracted Rust program. -/
theorem endpoint_precision :
    direct_group.PREFIX_BITS.val = 16 ∨ direct_group.PREFIX_BITS.val = 20 := by
  decide +kernel

/-- The relative bound, the floor, and both one-sided bounds, all at
the precision selected by the program. -/
def EndpointEstimate (w D : ℕ) (x : ℝ) (words : Std.U64 × Std.U64) : Prop :=
  let h := direct_group.PREFIX_BITS.val
  let v := beforeFloor h w D
  let T := scaledDensity h w x
  let z : ℝ := ((2 ^ 64 * words.1.val + words.2.val : ℕ) : ℝ)
  let ε := (2 : ℝ) ^ (-(4832 : ℝ) / 100)
  |v / T - 1| < ε ∧ (v - 1 < z ∧ z ≤ v) ∧ ((1 - ε) * T - 1 < z ∧ z < (1 + ε) * T)

/-- Both `shared` and `independent80` evaluate exactly this circuit. -/
theorem endpoint_paper (distance ss scale : Std.U64) (w : ℕ) (x : ℝ)
    (hss : ss.val = scaledSquareOf w) (hs : scale.val = scaleOf w)
    (hw : IsigmaOK w) (hx0 : 0 ≤ x) (hx1 : x ≤ 37 / 2)
    (hD : |(distance.val : ℝ) / 2 ^ 58 - x| ≤ 1 / 2 ^ 58) :
    direct_group.endpoint distance ss scale ⦃ words =>
      EndpointEstimate w distance.val x words ⦄ := by
  have bits : direct_group.PREFIX_BITS.val < 64 := by
    rcases endpoint_precision with h | h <;> rw [h] <;> decide
  obtain ⟨words, hres, h1, h2⟩ := exists_ok_of_spec
    (endpointAt_spec direct_group.PREFIX_BITS rfl bits distance ss scale)
  rw [hres]
  simp only [WP.spec_ok, EndpointEstimate]
  rw [h1, h2, hss, hs]
  exact ⟨relative_before_floor _ w _ x hw hx0 hx1 hD,
    grid_floor _ w _ bits.le hw, paper_endpoint _ w _ x bits.le hw hx0 hx1 hD⟩

/-- At a sampler cell the distance hypothesis follows from the center
word and the cell index. No separate approximation hypothesis is needed. -/
theorem endpoint_cell (center width distance ss scale : Std.U64) (i : ℕ)
    (hi : i < 36) (hw : IsigmaOK width.val)
    (hd : distance.val = distOf center.val i)
    (hss : ss.val = scaledSquareOf width.val) (hs : scale.val = scaleOf width.val) :
    direct_group.endpoint distance ss scale ⦃ words =>
      EndpointEstimate width.val distance.val
        |((cellOut center.val i : ℤ) : ℝ) - (center.val : ℝ) / 2 ^ 64| words ⦄ := by
  obtain ⟨hD, hx, -⟩ := cell_dist center.val i (by scalar_tac) hi
  rw [← hd] at hD
  exact endpoint_paper distance ss scale width.val _ hss hs hw (abs_nonneg _) hx hD

/-- An endpoint guarantee independent of the block layout. -/
structure EndpointProof : Prop where
  precision : direct_group.PREFIX_BITS.val = 16 ∨ direct_group.PREFIX_BITS.val = 20
  cell : ∀ (center width distance ss scale : Std.U64) (i : ℕ),
    i < 36 → IsigmaOK width.val →
    distance.val = distOf center.val i →
    ss.val = scaledSquareOf width.val → scale.val = scaleOf width.val →
    direct_group.endpoint distance ss scale ⦃ words =>
      EndpointEstimate width.val distance.val
        |((cellOut center.val i : ℤ) : ℝ) - (center.val : ℝ) / 2 ^ 64| words ⦄

theorem endpoint_proof : EndpointProof := ⟨endpoint_precision, endpoint_cell⟩

end FalconQ64.Refine.DirectGroup
