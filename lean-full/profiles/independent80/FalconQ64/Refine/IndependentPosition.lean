/-
The actual independent80 decoder and draw_pair, observed at either component.
Rust receives the two fractional center words. As in the signer, the integer
part is added to the returned offset to express an absolute coordinate.
-/
import FalconQ64.Refine.IndependentWords
import FalconQ64.Math.IndependentCellFormula
import FalconQ64.Math.IndependentProposition

set_option autoImplicit false

namespace FalconQ64.Refine.IndependentPosition

open Aeneas Aeneas.Std Result
open FalconQ64.Spec (Degree isigmaBounds)
open FalconQ64.Spec.PathDist (dens)
open FalconQ64.Spec.Walk (Tables Target stepSlot)
open FalconQ64.Spec.Storage (ExpandedKey degreeOf)
open FalconQ64.Spec.IndependentSigner (directQKernel)
open FalconQ64.Math.DirectLeafMoment (cells leafSupport)
open FalconQ64.Spec.IndependentGroup
open FalconQ64.Refine.IndependentLaw
open FalconQ64.Math.IndependentLeafAlgorithm
open FalconQ64.Math (renyiNatPMF renyiNatPMF_map_injective dens_map_injective)
open FalconQ64.Math.FullLeaf (betaN delta)
open FalconQ64.Math.CandidateDist (gaussPMF fxCenter)

def centers (c : Fin 2 → ℤ) : Centers :=
  Std.Array.make 2#usize
    [Std.U64.ofNatCore (fraction (c 0)) (fraction_lt _),
     Std.U64.ofNatCore (fraction (c 1)) (fraction_lt _)] (by rfl)

theorem center_eq (c : Fin 2 → ℤ) (j : Fin 2) : center (centers c) j.val = fraction (c j) := by
  fin_cases j <;> simp [center, centers, Std.Array.make_val, Std.U64.ofNatCore_val_eq]

/-- The ten bytes used by this position, packed as an integer in the paper. -/
def sampleAt (slot : Std.Usize) (j : Fin 2) (b : Block640) : Fin (2 ^ 80) :=
  pack80 (decodeBlock b ⟨2 * (slot.val % 32) + j.val, by omega⟩)

def rustPosition (deg : Degree) (w : Std.U64) (c : Fin 2 → ℤ) (slot : Std.Usize)
    (j : Fin 2) (init : Cells) (a : Std.Array Std.U8 640#usize) : Result ℤ := do
  let out ← rustPair deg w (centers c) slot init a
  ok (intPart (c j) + if j.val = 0 then out.1 else out.2)

/-- Equality holds for every input array, without any randomness or width hypothesis.
The left side still carries the failure and divergence constructors of Aeneas. -/
theorem rustPosition_eq (deg : Degree) (w : Std.U64) (c : Fin 2 → ℤ) (slot : Std.Usize)
    (j : Fin 2) (init : Cells) (a : Std.Array Std.U8 640#usize) :
    rustPosition deg w c slot j init a =
      ok (draw80 deg w.val (c j) (sampleAt slot j (Block640.ofArray a))) := by
  have hw : w.val < 2 ^ 64 := by scalar_tac
  have hc₀ : center (centers c) 0 = fraction (c 0) := center_eq c 0
  have hc₁ : center (centers c) 1 = fraction (c 1) := center_eq c 1
  rw [rustPosition, rustPair_eq, bind_ok, hc₀, hc₁, sampleAt, draw80_pack deg _ _ _ hw]
  fin_cases j <;> rfl

/-- Read the same word through the extracted low_word and the header decoder. -/
theorem rustPosition_read (deg : Degree) (w : Std.U64) (c : Fin 2 → ℤ) (slot : Std.Usize)
    (j : Fin 2) (init : Cells) (a : Std.Array Std.U8 640#usize) :
    ∃ u : Fin (2 ^ 80),
      IndependentWords.readWord a ⟨2 * (slot.val % 32) + j.val, by omega⟩ = ok u ∧
      rustPosition deg w c slot j init a = ok (draw80 deg w.val (c j) u) :=
  ⟨_, IndependentWords.readWord_eq a _, rustPosition_eq deg w c slot j init a⟩

/-- At the example prefix, the actual call implements the paper's test for
every suffix. At equality the sampler returns the nearest integer, 10. -/
theorem rustPosition_example (w : Std.U64) (c : Fin 2 → ℤ) (slot : Std.Usize)
    (j : Fin 2) (init : Cells) (a : Std.Array Std.U8 640#usize)
    (hw : w.val = PaperExample.V) (hc : c j = PaperExample.C)
    (hp : prefixOf (Block640.ofArray a) (2 * (slot.val % 32) + j.val) = 29601) :
    rustPosition .n512 w c slot j init a = ok
      (if lowWord (Block640.ofArray a) (2 * (slot.val % 32) + j.val) < PaperExample.low
       then 12 else 10) := by
  let i := 2 * (slot.val % 32) + j.val
  let b := Block640.ofArray a
  have hs : sampleAt slot j b = PaperExample.input (lowWord b i) (lowWord_lt b i) := by
    apply Fin.ext
    rw [sampleAt, pack80_val]
    change 2 ^ 64 * prefixOf b i + lowWord b i = 2 ^ 64 * 29601 + lowWord b i
    rw [show prefixOf b i = 29601 from hp]
  rw [rustPosition_eq, hw, hc, hs, PaperExample.boundary]

/-- A concrete array with the uniform 640-byte distribution induces exactly
the paper's single-input law, for arbitrary signed centers in either position. -/
theorem rustPosition_dist (deg : Degree) (w : Std.U64) (c : Fin 2 → ℤ) (slot : Std.Usize)
    (j : Fin 2) (init : Cells) :
    (uniformBlock.map byteArray).map (rustPosition deg w c slot j init) =
      (inputLaw deg w.val (c j)).map Result.ok := by
  have hw : w.val < 2 ^ 64 := by scalar_tac
  rw [inputLaw_eq deg w.val _ hw, ← center_eq c j,
    ← returnedValue_dist deg w (centers c) slot j init, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  apply congrArg (fun f => uniformBlock.map f)
  funext b
  have he := Result.ok_injective
    ((returnedValue_spec deg w (centers c) slot j init b).symm.trans
      (decodedPosition_eq deg w (centers c) slot j init b))
  rw [center_eq] at he
  simp only [Function.comp_apply, rustPosition_eq, ofArray_byteArray, sampleAt,
    draw80_pack deg _ _ _ hw, he]
  rfl

/-- When this call is given the width word and center of a candidate
step, its translated marginal is exactly that step's kernel. The other
coordinate of the call may have any center. -/
theorem rustPosition_kernel (S : Tables) (t : ExpandedKey) (tg : Target) (pre : List ℤ)
    (w : Std.U64) (c : Fin 2 → ℤ) (slot : Std.Usize) (j : Fin 2) (init : Cells)
    (hw : w.val = t.leaves.getD (stepSlot t.n pre.length) 0)
    (hc : c j = fxCenter S t tg pre) :
    (uniformBlock.map byteArray).map (rustPosition (degreeOf t.logn) w c slot j init) =
      (directQKernel S t tg pre).map Result.ok := by
  have hlt : w.val < 2 ^ 64 := by scalar_tac
  rw [rustPosition_dist, inputLaw_eq _ _ _ hlt, hw, hc]
  rfl

/-- The full grid law for the result of a call, before the Gaussian comparison. -/
theorem rustPosition_grid (deg : Degree) (w : Std.U64) (c : Fin 2 → ℤ) (slot : Std.Usize)
    (j : Fin 2) (init : Cells)
    (hw₁ : (isigmaBounds deg).1 ≤ w.val) (hw₂ : w.val ≤ (isigmaBounds deg).2) :
    let q := (uniformBlock.map byteArray).map (rustPosition deg w c slot j init)
    let m := nearest (c j)
    (∀ z ∈ cells m, dens q (ok z) = (algorithmWeight 16 w.val (c j) z : ℝ) / 2 ^ 80) ∧
    dens q (ok m) = 1 - ∑ z ∈ cells m, (algorithmWeight 16 w.val (c j) z : ℝ) / 2 ^ 80 ∧
    ∀ z ∉ leafSupport m, dens q (ok z) = 0 := by
  simp only [rustPosition_dist, dens_map_injective Result.ok_injective, weight16_paper]
  exact gridLaw deg w.val (c j) hw₁ hw₂

/-- Proposition 2 on the actual extracted code. The postprocessing is
integer translation, and the same success tag is kept for the two laws. -/
theorem rustPosition_divergence (deg : Degree) (w : Std.U64) (c : Fin 2 → ℤ)
    (slot : Std.Usize) (j : Fin 2) (init : Cells)
    (hw₁ : (isigmaBounds deg).1 ≤ w.val) (hw₂ : w.val ≤ (isigmaBounds deg).2) :
    renyiNatPMF (betaN deg : ℝ)
      ((uniformBlock.map byteArray).map (rustPosition deg w c slot j init))
      ((gaussPMF ((c j : ℝ) / 2 ^ 64) ((w.val : ℝ) / 2 ^ 64)).map Result.ok) < delta deg := by
  have hβ : (betaN deg : ℝ) ≠ 0 := by cases deg <;> norm_num [betaN]
  rw [rustPosition_dist, renyiNatPMF_map_injective Result.ok_injective hβ]
  exact proposition_two deg w.val (c j) hw₁ hw₂

end FalconQ64.Refine.IndependentPosition
