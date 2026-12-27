/-
Appendix A.3 for the exact root bytes consumed by the signing key.
Both the root reads and the downstream root multiplication are translated
Rust operations. The Fourier error concerns the stored multipliers.
-/
import FalconQ64.Math.FullExpansionRootOperator
import FalconQ64.Refine.FullExpansionPrecision

set_option autoImplicit false

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.FullExpansion

open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.KeyDomain
open FalconQ64.Spec.DirectSigner (prepXof directCodeTables)
open FalconQ64.Math.FullExpansion (UnitModQ Admission Traversal)
open FalconQ64.Refine.FullRust (KeyInput install)

variable {X : List ℕ → ℕ → ℕ} {n : ℕ} {f g F G : Poly n}
  {sk : Slice Std.U8} {t : Storage.ExpandedKey} {v : alloc.vec.Vec Std.U8} {key : signing.SigningKey}

structure Roots (key : signing.SigningKey) (t : Storage.ExpandedKey) (f g F G : Poly n) : Prop where
  estimate : Math.FullExpansion.Root.Estimate t.roots f g F G
  read : ∀ i < n, ∃ cell : Slice Std.U8, ∃ z : Std.I128,
    cell.val = key.root.val.drop (10 * i) ∧ read_root cell = ok z ∧ z.val = t.roots.getD i 0
  multiply : ∀ words : Slice signing.fixed.TreeWord, words.length = n →
    ∃ out, signing.fixed.mul_root words key.root = ok out ∧ out.length = n ∧
      ∀ i < n, FixedLimb.twAt out i = Spec.Fixed.mulRoot t (FixedLimb.twAt words) i

theorem CodeSuccess.roots {xof : Expand.Xof}
    (hc : CodeSuccess sk n t v key) (hx : Prepare.ShakeRefines xof)
    (he : Encoded n (bytesOf sk.val) f g F) (hu : UnitModQ f) (hk : KeyCond n f g F G)
    (ha : Admission xof Prepare.codeTables Refine.Tree.kappaCode (bytesOf sk.val) f g F G t) :
    Roots key t f g F G := by
  have hr : key.root.val.map (·.val) = t.roots.flatMap Storage.rootCell := hc.view.2.2.2.2.1
  have hin := ha.guarantee.in_range
  refine ⟨ha.root_estimate (Prepare.shakeRefines_seedBytes xof hx) code_certified he hu hk, ?_, ?_⟩
  · intro i hi
    have hlen := congrArg List.length hr
    obtain ⟨_, _, _, _, hl, _⟩ := hin
    rw [List.length_map, Math.Storage.length_flatMap_const _ _ _ Math.Storage.rootCell_length,
      hl, ha.degree, Storage.rootCellBytes] at hlen
    have hd : (key.root.val.drop (10 * i)).length ≤ Usize.max := by
      apply le_trans _ (by scalar_tac : 2 ^ 16 ≤ Usize.max)
      rw [List.length_drop, hlen]
      have := hk.deg
      omega
    let cell := Slice.from (key.root.val.drop (10 * i)) hd
    have hv : cell.val = key.root.val.drop (10 * i) := Slice.from_val _ _
    have hsize : Storage.rootCellBytes ≤ cell.length := by
      rw [Storage.rootCellBytes, Slice.length, hv, List.length_drop, hlen]
      omega
    obtain ⟨z, hs, hz⟩ := FixedLimbAux.read_root_spec cell hsize
    refine ⟨cell, z, hv, hs, ?_⟩
    rw [hz, hv, FixedLimbAux.StorageAux.bytesOf_drop]
    exact FixedLimb.root_cell_val t ha.guarantee.in_range key.root hr i (by rw [ha.degree]; exact hi)
  · intro words hlen
    obtain ⟨out, ho, hl, hw⟩ := FixedLimb.mul_root_spec words key.root t hin hr
      (by rw [ha.degree]; exact hlen)
    rw [ha.degree] at hw
    exact ⟨out, ho, hl.trans hlen, hw⟩

/-- No registration premise is needed for the root and leaf accuracy. -/
theorem ExternalPrefix.both_tables (hx : ExternalPrefix X) (raw : Slice Std.U8)
    (he : Encoded n (bytesOf raw.val) f g F) (hu : UnitModQ f) (hk : KeyCond n f g F G) :
    ∃ a bytes k,
      Admission (prepXof X) Prepare.codeTables Refine.Tree.kappaCode (bytesOf raw.val) f g F G a ∧
      CodeSuccess raw n a bytes k ∧ prepareAndRead raw = ok (some k) ∧
      Roots k a f g F G ∧ Widths k a f g ∧
      Traversal directCodeTables a f g F G ∧ ExecutableEstimate k a f g F G := by
  obtain ⟨a, bytes, k, ha, hc, hr, hw, ht, hm⟩ := hx.precision raw he hu hk
  exact ⟨a, bytes, k, ha, hc, hr, hc.roots (xof := prepXof X) hx.refines he hu hk ha, hw, ht, hm⟩

theorem ExternalPrefix.install_tables (hx : ExternalPrefix X) (x : KeyInput n X) :
    let k := install hx.refines x
    Registered x k ∧ Roots k.runtimeKey k.mathKey.t x.f x.g x.F x.G ∧
      Widths k.runtimeKey k.mathKey.t x.f x.g := by
  have hi := hx.installed x
  obtain ⟨bytes, hc⟩ := hi.installed.code
  exact ⟨hi, hc.roots (xof := prepXof X) hx.refines x.encoded x.unit x.conditions
    hi.installed.admission, hx.install_precision x⟩

end FalconQ64.Refine.FullExpansion
