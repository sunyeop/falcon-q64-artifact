/-
The correspondence between an admissible mathematical policy and the
machine words used by the extraction is two-way. In particular the pair
policy used by the signing proof can be passed directly to draw_pair.
-/
import FalconQ64.Refine.IndependentLaw
import FalconQ64.Spec.DirectModel
import FalconQ64.Math.Storage

set_option autoImplicit false

namespace FalconQ64.Refine.IndependentBound

open Aeneas Aeneas.Std Result
open FalconQ64.Spec (Degree isigmaBounds)
open FalconQ64.Spec.Storage (ExpandedKey InRange degreeOf)
open FalconQ64.Spec.IndependentGroup
open FalconQ64.Refine.IndependentLaw
open FalconQ64.Spec.DirectSigner (PolicyAdmitted)
open FalconQ64.Spec.DirectGroup (Policy)

theorem center_lt (cs : Centers) (j : ℕ) : center cs j < 2 ^ 64 := by
  unfold center
  scalar_tac

/-- Range checks on the isigma words suffice. The centers are already
extracted u64 values. -/
def WidthsOK (deg : Degree) (π : WordPolicy) : Prop :=
  ∀ pre, (isigmaBounds deg).1 ≤ (π pre).1.val ∧ (π pre).1.val ≤ (isigmaBounds deg).2

theorem policy_admitted {deg : Degree} {π : WordPolicy} (hπ : WidthsOK deg π) :
    PolicyAdmitted deg (policy π) :=
  fun pre => ⟨(hπ pre).1, (hπ pre).2, center_lt (π pre).2 0, center_lt (π pre).2 1⟩

/-- The admission condition follows from reading any valid leaf slot.
The choice of that slot may depend on the previous outputs. -/
theorem widthsOK_of_storage (t : ExpandedKey) (hin : InRange t) (π : WordPolicy)
    (slot : List ℤ → Fin t.n)
    (hw : ∀ pre, (π pre).1.val = t.leaves.getD (slot pre).val 0) :
    WidthsOK (degreeOf t.logn) π := by
  obtain ⟨-, -, -, -, -, hlen, -, -, -, -, -, -, -, hleaves, -, -, -⟩ := hin
  intro pre
  have hslot : (slot pre).val < t.leaves.length := by rw [hlen]; exact (slot pre).isLt
  rw [hw, List.getD_eq_getElem _ _ hslot]
  exact hleaves _ (List.getElem_mem hslot)

/-- Encode every admissible pair without reducing a word modulo 2^64. -/
def wordPolicy {deg : Degree} (π : Policy) (hπ : PolicyAdmitted deg π) : WordPolicy :=
  fun pre =>
    (Std.U64.ofNatCore (π pre).isigma
      ((hπ pre).2.1.trans_lt (FalconQ64.Math.Storage.isigmaBounds_lt deg)),
     Std.Array.make 2#usize
      [Std.U64.ofNatCore (π pre).c0 (hπ pre).2.2.1,
       Std.U64.ofNatCore (π pre).c1 (hπ pre).2.2.2] (by rfl))

theorem policy_wordPolicy {deg : Degree} (π : Policy) (hπ : PolicyAdmitted deg π) :
    policy (wordPolicy π hπ) = π := by
  funext pre
  simp [policy, wordPolicy, center, Std.Array.make_val, Std.U64.ofNatCore_val_eq]

theorem wordPolicy_widthsOK {deg : Degree} (π : Policy) (hπ : PolicyAdmitted deg π) :
    WidthsOK deg (wordPolicy π hπ) := by
  intro pre
  simp only [wordPolicy, Std.U64.ofNatCore_val_eq]
  exact ⟨(hπ pre).1, (hπ pre).2.1⟩

/-- The degree, policy and bytes on the right are the mathematical inputs
themselves. On the left they drive the extracted decoder and all pairs. -/
theorem codedBlock_eq (deg : Degree) (π : Policy) (hπ : PolicyAdmitted deg π) (init : Cells)
    (b : Block640) :
    extractedBlock deg (wordPolicy π hπ) init b = ok (runBlock deg π b) := by
  rw [extractedBlock_eq, policy_wordPolicy]

theorem codedBlock_dist (deg : Degree) (π : Policy) (hπ : PolicyAdmitted deg π) (init : Cells) :
    uniformBlock.map (extractedBlock deg (wordPolicy π hπ) init) =
      (blockDist deg π).map Result.ok := by
  rw [extractedBlock_dist, policy_wordPolicy]

end FalconQ64.Refine.IndependentBound
