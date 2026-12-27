/-
Connect the exact input domain and return bytes to a causal 2n-step
numeric traversal. The stream randomness is deliberately absent from
these statements. The registered hash is required only at signer setup.
-/
import FalconQ64.Math.FullExpansionTraversal
import FalconQ64.Refine.FullExpansionGeneratedKey
import FalconQ64.Spec.DirectSignerCommon

set_option autoImplicit false

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.FullExpansion

open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.KeyDomain
open FalconQ64.Spec.DirectSigner (directCodeTables)
open FalconQ64.Math.FullExpansion (UnitModQ Admission Traversal)
open FalconQ64.Refine.Prepare (ShakeRefines codeTables)

variable {xof : Expand.Xof} {n : ℕ} {f g F G : Poly n}
  {raw : Slice Std.U8} {t : Storage.ExpandedKey}
  {v : alloc.vec.Vec Std.U8} {key : signing.SigningKey}

/-- The exact concrete polynomial fields, hash and private seed seen by
the parsed signing key. This is stronger than the field ranges alone. -/
theorem CodeSuccess.fields (hc : CodeSuccess raw n t v key)
    (ha : Admission xof codeTables Refine.Tree.kappaCode (bytesOf raw.val) f g F G t) :
    (bytesOf key.f.val).map (Storage.signExtend 8) = List.ofFn f ∧
    (bytesOf key.big_f.val).map (Storage.signExtend 8) = List.ofFn F ∧
    bytesOf key.hashed_public.val = storedHash n (bytesOf raw.val) ∧
    bytesOf key.hashed_fg.val = Expand.expansionSeed xof (bytesOf raw.val) (fieldLen n) ∧
    bytesOf key.h.val = ((List.ofFn (publicKey n f g)).map Storage.hStored).flatMap Storage.hCell := by
  obtain ⟨_, _, _, hh, _, _, _, hp, hs⟩ := hc.view
  exact ⟨hc.raw_fg.1.trans ha.guarantee.f_eq, hc.raw_fg.2.trans ha.guarantee.bigF_eq,
    hp.trans ha.guarantee.hashPub_eq, hs.trans ha.guarantee.seed_eq,
    by rw [hh, ha.guarantee.h_eq]⟩

/-- The `into` result from a fresh workspace. The workspace condition
is now a derived fact about the extracted constructor. -/
theorem CodeSuccess.fresh (hc : CodeSuccess raw n t v key)
    (hn : n = 512 ∨ n = 1024) (lg : Std.Usize) (hl : lg.val = logn n)
    (out : Slice Std.U8) (hout : Math.FullExpansion.keyBytes n ≤ out.length) :
    ∃ w out' w',
      preparation.ExpandWorkspace.new lg = ok (some w) ∧
      preparation.prepare_key_q64_into raw out w = ok (true, out', w') ∧
      out'.length = out.length ∧
      out'.val.take (Math.FullExpansion.keyBytes n) = v.val ∧
      out'.val.drop (Math.FullExpansion.keyBytes n) =
        out.val.drop (Math.FullExpansion.keyBytes n) := by
  obtain ⟨w, hnew, hw, hg⟩ := workspace_initialized hn lg hl
  obtain ⟨out', w', hs⟩ := hc.into out w hw hg hout
  exact ⟨w, out', w', hnew, hs⟩

/-- One theorem for both builds, using the expanded bytes actually read
by the parsed key. The width and error witnesses precede the universal
quantifiers over all targets, histories and steps. -/
theorem traversal (hX : ShakeRefines xof)
    (hE : Encoded n (bytesOf raw.val) f g F) (hu : UnitModQ f) (hK : KeyCond n f g F G) :
    ∃ t v key,
      Admission xof codeTables Refine.Tree.kappaCode (bytesOf raw.val) f g F G t ∧
      CodeSuccess raw n t v key ∧ Traversal directCodeTables t f g F G := by
  obtain ⟨t, v, key, ha, hs, hc⟩ := theorem123 hX raw hE hu hK
  exact ⟨t, v, key, ha, hs, ha.traversal hK hc⟩

/-- The signed-key registration interface. All fields used by the signer
come from the same reader and the same prepared byte vector. -/
theorem signer_input (hX : DirectSigner.ShakeRefines xof)
    (hE : Encoded n (bytesOf raw.val) f g F) (hu : UnitModQ f) (hK : KeyCond n f g F G)
    (hH : storedHash n (bytesOf raw.val) =
      xof (encodePublic (logn n) (List.ofFn (publicKey n f g))) 64) :
    ∃ t v key,
      CodeSuccess raw n t v key ∧ DirectSigner.KeyView key t ∧ RawFG key t ∧
      Math.SignerSetup xof codeTables Refine.Tree.projectionTable directCodeTables true
        (bytesOf raw.val) f g F G (publicKey n f g) t ∧
      Traversal directCodeTables t f g F G := by
  obtain ⟨t, v, key, ha, hc, hw⟩ := traversal (xof := xof) hX hE hu hK
  exact ⟨t, v, key, hc, hc.view, hc.raw_fg, Math.FullExpansion.signer_setup
    (Prepare.shakeRefines_seedBytes _ hX) code_certified hE hu hK ha.prepared hH, hw⟩

end FalconQ64.Refine.FullExpansion
