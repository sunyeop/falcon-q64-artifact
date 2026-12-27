/-
A single independent80 block at a candidate boundary. The input group may
contain arbitrary bytes from a preceding block. Any positive number of
pairs up to 32 loads the next bytes and leaves the suffix untouched.
-/
import FalconQ64.Refine.IndependentPath
import FalconQ64.Refine.IndependentWords

set_option autoImplicit false

namespace FalconQ64.Refine.CandidateBlock

open Aeneas Aeneas.Std Result
open falcon_scalar FalconQ64.Spec
open FalconQ64.Spec.DirectGroup (Policy)
open FalconQ64.Spec.DirectSigner (streamDelivers PolicyAdmitted)
open FalconQ64.Spec.Storage (degreeOf)
open FalconQ64.Spec.IndependentGroup (Block640)
export FalconQ64.Spec.IndependentGroup (blockBytes positions runBlock)
export FalconQ64.Spec.IndependentSigner (directStreamLen distQd)
export FalconQ64.Math.IndependentCandidate (candBlocks candPath candFrom candPath_dist candFrom_snoc
  blockAt blockOut blockOut_length ofList_append)

abbrev Block := Block640
abbrev ofArray := Block640.ofArray
abbrev ofList := Block640.ofList
abbrev pairs : ℕ := 32
abbrev decoded := IndependentSigner.CellsDecoded

def counter (_ : signing.LeafGroup) : ℕ := 0

def steps (deg : Degree) (π : Policy) (b : Block) (m : ℕ) : List ℤ × ℕ :=
  (IndependentGroup.runSteps deg π b m, 0)

theorem steps_full (deg : Degree) (π : Policy) (b : Block) :
    (steps deg π b pairs).1 = runBlock deg π b := rfl

noncomputable def drawSteps {d : Degree} (π : Policy) (hπ : PolicyAdmitted d π)
    (g : signing.LeafGroup) (r : shake.Shake256Reader) (m : ℕ) :
    Result (List ℤ × signing.LeafGroup × shake.Shake256Reader) :=
  IndependentReader.readerSteps (IndependentBound.wordPolicy π hπ) g r m

open FalconQ64.Refine.IndependentStream (consumed_bytes)
open FalconQ64.Refine.IndependentReader (tapeOf)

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
  have hr' : streamDelivers r (tapeOf (Block640.ofList u) ++ (u.drop blockBytes ++ tail)) := by
    rw [← Math.IndependentCandidate.ofList_take_append u tail hu,
      consumed_bytes g r _ hr (by rw [List.length_append]; omega),
      ← List.drop_append_of_le_length hu, List.take_append_drop]
    exact hr
  obtain ⟨g', r', he, hl, hs, hb⟩ :=
    IndependentReader.readerSteps_eq (IndependentBound.wordPolicy π hπ) g r
      (Block640.ofList u) (u.drop blockBytes ++ tail) hg hr' m hm'
  rw [IndependentBound.policy_wordPolicy] at he
  rw [ite_eq_right hm.ne'] at hs
  exact ⟨g', r', he, hl, hs, (hb hm.ne').1, (hb hm.ne').2, rfl⟩

end FalconQ64.Refine.CandidateBlock
