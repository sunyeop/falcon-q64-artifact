import FalconQ64.Math.SamplerExamples
import FalconQ64.Refine.DirectGroup

open Aeneas Aeneas.Std Result
open falcon_scalar FalconQ64.Spec.DirectGroup
open FalconQ64.Spec.DirectSigner (descriptorWord)

namespace FalconQ64.Refine.DirectGroup

open FalconQ64.Math.IndependentLeafAlgorithm.PaperExample (V C)
open FalconQ64.Math.SamplerExamples (sharedLow shared_extensions)

/-- The worked example with the actual Rust draw. At the matching extension
the counter advances even if the reserve has already been exhausted. -/
theorem draw_one_example (c : Std.U64) (cell : Std.U32) (ss sc : Std.U64)
    (bytes : Std.Array Std.U8 376#usize) (used : Std.U32) (j : ℕ) (hj : j < 16)
    (hc : c.val = C.toNat % 2 ^ 64) (hss : ss.val = scaledSquareOf V)
    (hsc : sc.val = scaleOf V) (hu : used.val + 1 < 2 ^ 32)
    (hcell : cell.val = descriptorWord .n512 (16 * 29601 + j)) :
    let w := reserve (Block376.ofArray bytes) used.val
    ∃ z u, direct_group.draw_one c cell ss sc bytes used = ok (z, u) ∧
      10 + z.val = (if j < 7 ∨ j = 7 ∧ w < sharedLow then 12 else 10) ∧
      u.val = used.val + (if j = 7 then 1 else 0) := by
  intro w
  obtain ⟨z, u, hz, hv, hu'⟩ :=
    draw_one_spec_holds .n512 c cell ss sc bytes used (16 * 29601 + j)
      (by omega) hcell hu
  have h := shared_extensions j w hj
  refine ⟨z, u, hz, ?_, ?_⟩
  · rw [hv, hc, hss, hsc]
    exact congrArg Prod.fst h
  · have hreq := congrArg Prod.snd h
    simp only [Math.SamplerExamples.shared] at hreq
    rw [hu', hc, hss, hsc]
    dsimp only [w] at hreq
    simp only [one, hreq, decide_eq_true_eq]

end FalconQ64.Refine.DirectGroup
