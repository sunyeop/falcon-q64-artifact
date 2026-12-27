/-
A single shared block at a candidate boundary. The input group may
contain arbitrary bytes from a preceding block. Any positive number of
pairs up to 64 loads the next bytes and leaves the suffix untouched.
-/
import FalconQ64.Refine.DirectGroupDist
import FalconQ64.Math.DirectCandidate

set_option autoImplicit false

namespace FalconQ64.Refine.CandidateBlock

open Aeneas Aeneas.Std Result
open falcon_scalar FalconQ64.Spec
open FalconQ64.Spec.DirectGroup (Policy)
open FalconQ64.Spec.DirectSigner (streamDelivers PolicyAdmitted)
open FalconQ64.Spec.Storage (degreeOf)
open FalconQ64.Spec.DirectGroup (Block376)
export FalconQ64.Spec.DirectGroup (blockBytes positions runBlock)
export FalconQ64.Spec.DirectSigner (directStreamLen distQd)
export FalconQ64.Math.DirectCandidate (candBlocks candPath candFrom candPath_dist candFrom_snoc
  blockAt blockOut blockOut_length ofList_append)

abbrev Block := Block376
abbrev ofArray := Block376.ofArray
abbrev ofList := Block376.ofList
abbrev pairs : ℕ := 64
abbrev decoded := DirectSigner.CellsDecoded

def counter (g : signing.LeafGroup) : ℕ := g.used.val

def steps (deg : Degree) (π : Policy) (b : Block) (m : ℕ) : List ℤ × ℕ :=
  DirectGroup.runSteps deg π b m

theorem steps_full (deg : Degree) (π : Policy) (b : Block) :
    (steps deg π b pairs).1 = runBlock deg π b := rfl

noncomputable def drawSteps {d : Degree} (π : Policy) (_hπ : PolicyAdmitted d π)
    (g : signing.LeafGroup) (r : shake.Shake256Reader) (m : ℕ) :
    Result (List ℤ × signing.LeafGroup × shake.Shake256Reader) :=
  DirectGroupReader.readerSteps π g r m

open FalconQ64.Refine.DirectGroupReader (tapeOf tapeOf_length)
open FalconQ64.Spec.DirectSigner (bytesOf streamDelivers_read)

private theorem tapeOf_ofArray (a : Std.Array Std.U8 376#usize) :
    tapeOf (Block376.ofArray a) = bytesOf a.val := by
  apply List.ext_getElem
  · rw [tapeOf_length, bytesOf, List.length_map]
    simp [DirectGroup.blockBytes]
  · intro i hi _
    rw [tapeOf_length] at hi
    have h : i < 376 := hi
    simp only [tapeOf, List.getElem_ofFn, bytesOf, List.getElem_map]
    simpa only [Block376.byte, h, _root_.dite_true] using DirectGroup.ofArray_byte a i h

private theorem consumed_bytes (g : signing.LeafGroup) (r : shake.Shake256Reader) (tape : List ℕ)
    (hr : streamDelivers r tape) (hl : blockBytes ≤ tape.length) :
    tapeOf (Block376.ofList (tape.take blockBytes)) = tape.take blockBytes := by
  have h376 : (Array.to_slice g.bytes).length = blockBytes := by
    simp [Array.to_slice, DirectGroup.blockBytes]
  obtain ⟨_, out, _, hout, hval, _⟩ :=
    streamDelivers_read hr (Array.to_slice g.bytes) (by rw [h376]; exact hl)
  rw [h376] at hout hval
  have hbytes : bytesOf (Array.from_slice g.bytes out).val = tape.take blockBytes := by
    rw [Array.from_slice_val _ _ (by rw [← Slice.length, hout]; rfl)]
    exact hval
  rw [← hbytes]
  exact tapeOf_ofArray _

/-- The group after any nonempty initial sequence of pairs. Decoding,
the actual byte array and the position of the reader are all retained. -/
theorem drawSteps_eq {d : Degree} (π : Policy) (hπ : PolicyAdmitted d π)
    (g : signing.LeafGroup) (r : shake.Shake256Reader) (u tail : List ℕ)
    (hg : g.logn.val = 9 ∨ g.logn.val = 10) (hu : blockBytes ≤ u.length)
    (hr : streamDelivers r (u ++ tail)) (m : ℕ) (hm : 0 < m) (hm' : m ≤ pairs) :
    ∃ g' r', drawSteps π hπ g r m =
        ok ((steps (degreeOf g.logn.val) π (ofList u) m).1, g', r') ∧
      g'.logn = g.logn ∧ streamDelivers r' (u.drop blockBytes ++ tail) ∧
      ofArray g'.bytes = ofList u ∧ decoded (degreeOf g.logn.val) g'.bytes g'.cells ∧
      counter g' = (steps (degreeOf g.logn.val) π (ofList u) m).2 := by
  have hr' : streamDelivers r (tapeOf (Block376.ofList u) ++ (u.drop blockBytes ++ tail)) := by
    rw [← Math.DirectCandidate.ofList_take_append u tail hu,
      consumed_bytes g r _ hr (by rw [List.length_append]; omega),
      ← List.drop_append_of_le_length hu, List.take_append_drop]
    exact hr
  obtain ⟨g', r', he, hl, hs, hb⟩ :=
    DirectGroupReader.readerSteps_eq π (DirectGroupBlock.wordInputs_of_admitted hπ) g r
      (Block376.ofList u) (u.drop blockBytes ++ tail) hg hr' m hm'
  rw [ite_eq_right hm.ne'] at hs
  exact ⟨g', r', he, hl, hs, hb hm.ne'⟩

end FalconQ64.Refine.CandidateBlock
