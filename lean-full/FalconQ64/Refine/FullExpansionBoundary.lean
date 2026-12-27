/-
End-to-end statement for preparation. The outside SHAKE interface
consists only of the external primitive operations. The successful
reader, bytes, traversal estimates and workspace use one and the same
key. Both generated feature profiles check this source.
-/
import FalconQ64.Refine.FullExpansionPrimitives
import FalconQ64.Refine.FullExpansionTraversal

set_option autoImplicit false

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.FullExpansion

open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.KeyDomain
open FalconQ64.Spec.DirectSigner (directCodeTables)
open FalconQ64.Math.FullExpansion (UnitModQ Admission Traversal keyBytes)
open FalconQ64.Refine.Prepare (codeTables)

/-- Composition of the two extracted calls at the boundary used by a
signer. An empty option from the allocating entry is propagated. -/
noncomputable def prepareAndRead (sk : Slice Std.U8) : Result (Option signing.SigningKey) :=
  Aeneas.Std.bind (preparation.prepare_key_q64 sk) fun op =>
  match op with
  | none => ok none
  | some v => signing.SigningKey.from_prepared v.slice

/-- The event includes an empty option, an execution error or divergence. -/
def failed (r : Result (Option signing.SigningKey)) : Bool :=
  match r.match with
  | .ok (some _) => false
  | _ => true

variable {X : List ℕ → ℕ → ℕ} {n : ℕ} {f g F G : Poly n}

/-- Theorem 2 for an arbitrary slice directly from the external primitives. -/
theorem ExternalPrefix.all_inputs (hx : ExternalPrefix X) (sk : Slice Std.U8) :
    ∃ r, preparation.prepare_key_q64 sk = ok r ∧
      r.map (fun v => bytesOf v.val) =
        (Expand.prepare (fun m k => SignLoop.prefixBytes (X m) k) codeTables true
          (bytesOf sk.val)).map Storage.encode ∧
      (r = none ↔ Expand.prepare (fun m k => SignLoop.prefixBytes (X m) k) codeTables true
        (bytesOf sk.val) = none) :=
  theorem2 (xof := fun m k => SignLoop.prefixBytes (X m) k) hx.refines sk

/-- Theorems 1–3, without a stored-hash condition. All arithmetic and table
bounds are discharged, including the instantiated width and center estimates. -/
theorem ExternalPrefix.valid_key (hx : ExternalPrefix X) (sk : Slice Std.U8)
    (he : Encoded n (bytesOf sk.val) f g F) (hu : UnitModQ f) (hk : KeyCond n f g F G) :
    ∃ t v key,
      Admission (fun m k => SignLoop.prefixBytes (X m) k) codeTables
        Refine.Tree.kappaCode (bytesOf sk.val) f g F G t ∧
      CodeSuccess sk n t v key ∧ Traversal directCodeTables t f g F G ∧
      prepareAndRead sk = ok (some key) ∧
      ∀ (lg : Std.Usize) (out : Slice Std.U8), lg.val = logn n → keyBytes n ≤ out.length →
        ∃ w out' w', preparation.ExpandWorkspace.new lg = ok (some w) ∧
          preparation.prepare_key_q64_into sk out w = ok (true, out', w') ∧
          out'.length = out.length ∧ out'.val.take (keyBytes n) = v.val ∧
          out'.val.drop (keyBytes n) = out.val.drop (keyBytes n) := by
  obtain ⟨t, v, key, ha, hc, hw⟩ :=
    traversal (xof := fun m k => SignLoop.prefixBytes (X m) k) hx.refines he hu hk
  refine ⟨t, v, key, ha, hc, hw, ?_, fun lg out hl ho => hc.fresh hk.deg lg hl out ho⟩
  unfold prepareAndRead
  rw [hc.allocated, bind_ok]
  exact hc.reader v.slice rfl

/-- Under any law supported on valid raw keys, allocation and reading have
zero probability of returning no key, failing or diverging. -/
theorem ExternalPrefix.no_failure (hx : ExternalPrefix X) (μ : PMF (Slice Std.U8))
    (valid : ∀ sk ∈ μ.support, Math.FullExpansion.Valid (bytesOf sk.val)) :
    (μ.map (fun sk => failed (prepareAndRead sk))) true = 0 := by
  by_contra hn
  have hr := (PMF.mem_support_iff _ _).mpr hn
  rw [PMF.support_map] at hr
  obtain ⟨sk, hsk, heq⟩ := hr
  obtain ⟨n, f, g, F, G, he, hu, hk⟩ := valid sk hsk
  obtain ⟨_, _, key, _, _, _, ha, _⟩ := hx.valid_key sk he hu hk
  simp [ha, failed] at heq

end FalconQ64.Refine.FullExpansion
