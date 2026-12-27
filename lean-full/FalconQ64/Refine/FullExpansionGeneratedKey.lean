/-
Corollary 1 and Theorems 1–3 for the actual translated preparation
routines. The generator remains an external source of input bytes.
-/
import FalconQ64.Math.FullExpansionGeneratedKey
import FalconQ64.Refine.FullExpansion

set_option autoImplicit false

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.FullExpansion

open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.KeyDomain
open FalconQ64.Spec.DirectSigner (directCodeTables)
open FalconQ64.Math.FullExpansion (FixedGenerator Admission CenterEstimate)
open FalconQ64.Math.FullExpansion.Secret (encode)
open FalconQ64.Refine.Prepare (ShakeRefines codeTables)

variable {xof : Expand.Xof} {n : ℕ} {f g F G : Poly n} {hash : List ℕ}

/-- A byte string of either key format fits in an actual slice. -/
theorem bytes_slice {raw : List ℕ} (hsize : raw.length ≤ 2 ^ 16)
    (hbytes : ∀ x ∈ raw, x < 256) :
    ∃ sk : Slice Std.U8, bytesOf sk.val = raw := by
  let bytes := (raw.map (BitVec.ofNat 8)).map (@UScalar.mk UScalarTy.U8)
  have hh : bytes.length ≤ Usize.max := by
    rw [show bytes.length = raw.length by simp [bytes]]
    exact hsize.trans (by scalar_tac)
  refine ⟨Slice.from bytes hh, ?_⟩
  rw [Slice.from_val]
  unfold bytes
  rw [StorageAux.bytesOf_mk, List.map_map]
  conv_rhs => rw [← List.map_id raw]
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp, BitVec.toNat_ofNat, id]
  exact Nat.mod_eq_of_lt (hbytes x hx)

/-- Each encoded key fits in a concrete byte slice. -/
theorem encoded_slice {raw : List ℕ} (he : Encoded n raw f g F) :
    ∃ sk : Slice Std.U8, bytesOf sk.val = raw := by
  apply bytes_slice _ he.raw_bytes
  rw [he.raw_len]
  rcases he.deg with h | h <;> rw [h] <;> decide +kernel

/-- All slices having the generated key bytes are accepted. No condition
on whether their stored hash is the correct public hash is used. -/
theorem generated_key_valid (hX : ShakeRefines xof)
    (hg : FixedGenerator f g F G hash)
    (raw : Slice Std.U8) (hr : bytesOf raw.val = encode f g F hash) :
    ∃ t v key,
      Admission xof codeTables Refine.Tree.kappaCode (bytesOf raw.val) f g F G t ∧
      CodeSuccess raw n t v key ∧ t.hashPub = hash ∧
      CenterEstimate directCodeTables t f g F G := by
  have he : Encoded n (bytesOf raw.val) f g F := hr.symm ▸ hg.encoded
  obtain ⟨t, v, key, ha, hs, hc⟩ := theorem123 hX raw he hg.unit hg.conditions
  refine ⟨t, v, key, ha, hs, ?_, hc⟩
  rw [ha.guarantee.hashPub_eq, hr, Math.FullExpansion.Secret.hash_eq]

/-- Corollary 1, with the raw input slice and both preparation calls
constructed from the same external generator output. -/
theorem generated_key (hX : ShakeRefines xof) (hg : FixedGenerator f g F G hash) :
    ∃ raw : Slice Std.U8, ∃ t v key,
      bytesOf raw.val = encode f g F hash ∧
      Admission xof codeTables Refine.Tree.kappaCode (bytesOf raw.val) f g F G t ∧
      CodeSuccess raw n t v key ∧ t.hashPub = hash ∧
      CenterEstimate directCodeTables t f g F G := by
  obtain ⟨raw, hr⟩ := encoded_slice hg.encoded
  obtain ⟨t, v, key, hh⟩ := generated_key_valid hX hg raw hr
  exact ⟨raw, t, v, key, hr, hh⟩

end FalconQ64.Refine.FullExpansion
