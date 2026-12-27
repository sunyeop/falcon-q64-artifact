/-
The Appendix A.5 precision bound on the U64 read at each sampling step.
The key used for this computation is the output of the translated Rust
expansion and parser, including for the registered signing experiment.
-/
import FalconQ64.Math.FullExpansionLeaf
import FalconQ64.Refine.FullExpansionRun
import FalconQ64.Refine.DirectWalkAux

set_option autoImplicit false

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.FullExpansion

open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.KeyDomain
open FalconQ64.Spec.Walk (stepSlot storedSigma)
open FalconQ64.Spec.DirectSigner (prepXof directCodeTables)
open FalconQ64.Math.FullExpansion (UnitModQ Admission Traversal)
open FalconQ64.Math.IdealGeometry (stepSigma ig_stepSlot_lt)
open FalconQ64.Refine.FullRust (KeyInput install)

variable {X : List ℕ → ℕ → ℕ} {n : ℕ} {f g F G : Poly n}

private theorem byteOffset (j : ℕ) (hj : j ≤ 8192) : ∃ x : Std.Usize, x.val = j := by
  refine ⟨⟨BitVec.ofNat _ j⟩, ?_⟩
  show (BitVec.ofNat UScalarTy.Usize.numBits j).toNat = j
  rw [BitVec.toNat_ofNat, UScalarTy.Usize_numBits_eq]
  apply Nat.mod_eq_of_lt
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega

/-- Every compact cell is eight bytes. Both the slice access and the
conversion to a word in the translated leaf routine succeed. -/
def Widths (key : signing.SigningKey) (t : Storage.ExpandedKey) (f g : Poly n) : Prop :=
  ∀ i < 2 * n, ∃ st en : Std.Usize, ∃ s a,
    st.val = 8 * stepSlot n i ∧ en.val = st.val + 8 ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) key.leaves
      { start := st, «end» := en } = ok s ∧
    core.array.TryFromArrayCopySlice.try_from 8#usize core.marker.CopyU8 s = ok (.Ok a) ∧
    let w := (core.num.U64.from_le_bytes a).val
    let width := (2 : ℝ) ^ 64 / w
    w = t.leaves.getD (stepSlot n i) 0 ∧
    width = storedSigma t i ∧
    127 / 100 < width ∧ width < 1821 / 1000 ∧
    |width / stepSigma f g i - 1| < 1086 * Math.uT

theorem CodeSuccess.widths {xof : Expand.Xof} {sk : Slice Std.U8}
    {t : Storage.ExpandedKey} {v : alloc.vec.Vec Std.U8} {key : signing.SigningKey}
    (hc : CodeSuccess sk n t v key) (hx : Prepare.ShakeRefines xof)
    (he : Encoded n (bytesOf sk.val) f g F) (hu : UnitModQ f) (hk : KeyCond n f g F G)
    (ha : Admission xof Prepare.codeTables Refine.Tree.kappaCode (bytesOf sk.val) f g F G t) :
    Widths key t f g := by
  intro i hi
  have hn := hk.deg
  have hslot := ig_stepSlot_lt n i (by omega) hi
  obtain ⟨st, hst⟩ := byteOffset (8 * stepSlot n i) (by omega)
  obtain ⟨en, hen⟩ := byteOffset (st.val + 8) (by omega)
  obtain ⟨s, a, hs, hr, hw⟩ := DirectWalkAux.leaf_inv key t hc.view ha.guarantee.in_range
    (stepSlot n i) (by rw [ha.degree]; exact hslot) st en
      (by rw [ha.guarantee.compact_eq]; exact hst) hen
  have hp := ha.step_precision (Prepare.shakeRefines_seedBytes xof hx) code_certified he hu hk i hi
  have heq : (2 : ℝ) ^ 64 / (core.num.U64.from_le_bytes a).val = storedSigma t i := by
    rw [hw, storedSigma, ha.degree]
  exact ⟨st, en, s, a, hst, hen, hs, hr, hw, heq, by rw [heq]; exact hp⟩

theorem ExternalPrefix.precision (hx : ExternalPrefix X) (sk : Slice Std.U8)
    (he : Encoded n (bytesOf sk.val) f g F) (hu : UnitModQ f) (hk : KeyCond n f g F G) :
    ∃ t v key,
      Admission (prepXof X) Prepare.codeTables Refine.Tree.kappaCode (bytesOf sk.val) f g F G t ∧
      CodeSuccess sk n t v key ∧ prepareAndRead sk = ok (some key) ∧
      Widths key t f g ∧ Traversal directCodeTables t f g F G ∧ ExecutableEstimate key t f g F G := by
  obtain ⟨t, v, key, ha, hc, hr, ht, hm⟩ := hx.rust_centers sk he hu hk
  exact ⟨t, v, key, ha, hc, hr, hc.widths (xof := prepXof X) hx.refines he hu hk ha, ht, hm⟩

theorem ExternalPrefix.install_precision (hx : ExternalPrefix X) (x : KeyInput n X) :
    Widths (install hx.refines x).runtimeKey (install hx.refines x).mathKey.t x.f x.g := by
  have hi := (hx.installed x).installed
  obtain ⟨v, hc⟩ := hi.code
  exact hc.widths (xof := prepXof X) hx.refines x.encoded x.unit x.conditions hi.admission

end FalconQ64.Refine.FullExpansion
