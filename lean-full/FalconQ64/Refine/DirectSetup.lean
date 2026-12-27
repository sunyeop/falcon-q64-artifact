/-
Setup side of the direct signer: the hypothesis `hS : Math.SignerSetup … directCodeTables …` of the
direct-signer theorems, discharged for the record returned by the extracted
`preparation.prepare_key_q64` on an admitted secret key, together with the signer's view of the
returned bytes (`SigningKey::from_prepared` succeeds with `KeyView ∧ RawFG`).

The code writes the compact format only, so the record has `compact = true`. The stored hash of
the public key is copied by the expansion; that it is SHAKE256 of the encoded public key is the
key-registration hypothesis `hH`, passed through as `SignerSetup.hash_ok`.

The online tables are `Spec.DirectSigner.directCodeTables` (= `Refine.FixedLimb.codeTables`,
`rfl`) with the table certificates of `Refine/DirectTables.lean`; the reader conclusion is
`Refine.from_prepared_rawFG` (`KeyView ∧ RawFG`). The Math-level definitions are
`Math.SignerSetup` and `Math.Theorem1`.

Composition: `Math.Theorem1.theorem1` (with `Refine.Prepare.shakeRefines_seedBytes`,
`Refine.Spectrum.twiddleTable_close`, `Refine.Spectrum.selfadjConsts_eq`, `Refine.Tree.phaseTable_bounded`,
`Refine.Tree.phaseTable_close`),
`Refine.Prepare.prepare_key_q64_spec`, `DirectTables.codeTables_projection`,
`DirectTables.codeTables_rotation`, `FixedLimb.codeTables_words`, `DirectTables.codeTables_slope_one`,
`Math.Storage.decode_encode`, `Refine.from_prepared_rawFG`.

Rust: `preparation/mod.rs::prepare_key_q64`, `signing/mod.rs::SigningKey::from_prepared`.
-/
import FalconQ64.Refine.DirectTables
import FalconQ64.Refine.Prepare
import FalconQ64.Spec.DirectSignerCommon
import FalconQ64.Math.SignerSetup

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.DirectSetup

open falcon_scalar
open FalconQ64.Spec

/-- **prepare_signerSetup**: on the key domain of `Spec.KeyDomain` (`Encoded`, `Matching`,
`KeyCond`) with the registered hash `hH` (stored hash = SHAKE256 of the encoded public key),
`prepare_key_q64` returns the serialization of a record `t` with `SignerSetup` for the code's
expansion tables (`Refine.Prepare.codeTables`), projection words (`Refine.Tree.projectionTable`),
online tables (`directCodeTables`) and the compact format, and `from_prepared` reads the bytes
with `KeyView` and `RawFG`. -/
theorem prepare_signerSetup (xof : Spec.Expand.Xof) (hX : Spec.DirectSigner.ShakeRefines xof)
    (raw : Slice Std.U8) {n : ℕ} {f g F G : KeyDomain.Poly n}
    {h : Fin n → ℕ}
    (hE : KeyDomain.Encoded n (Spec.DirectSigner.bytesOf raw.val) f g F)
    (hM : KeyDomain.Matching n f g h) (hK : KeyDomain.KeyCond n f g F G)
    (hH : KeyDomain.storedHash n (Spec.DirectSigner.bytesOf raw.val) =
      xof (KeyDomain.encodePublic (KeyDomain.logn n) (List.ofFn h)) 64) :
    ∃ v t, preparation.prepare_key_q64 raw = ok (some v) ∧
      Spec.DirectSigner.bytesOf v.val = Storage.encode t ∧
      Math.SignerSetup xof Refine.Prepare.codeTables Refine.Tree.projectionTable
        Spec.DirectSigner.directCodeTables true
        (Spec.DirectSigner.bytesOf raw.val) f g F G h t ∧
      ∀ s : Slice Std.U8, s.val = v.val →
        ∃ k, signing.SigningKey.from_prepared s = ok (some k) ∧
          Spec.DirectSigner.KeyView k t ∧ Refine.RawFG k t := by
  have hX' : Refine.Prepare.ShakeRefines xof := hX
  change KeyDomain.Encoded n (Refine.bytesOf raw.val) f g F at hE
  change KeyDomain.storedHash n (Refine.bytesOf raw.val) =
    xof (KeyDomain.encodePublic (KeyDomain.logn n) (List.ofFn h)) 64 at hH
  obtain ⟨t, ht, hG⟩ := Math.Theorem1.theorem1 xof (Refine.Prepare.shakeRefines_seedBytes xof hX')
    Refine.Prepare.codeTables Refine.Spectrum.twiddleTable_close Refine.Spectrum.selfadjConsts_eq
    Refine.Tree.phaseTable_bounded Refine.Tree.kappaCode Refine.Tree.phaseTable_close true hE hM hK
  obtain ⟨r, hr, hv⟩ := Refine.Prepare.prepare_key_q64_spec xof hX' raw
  rw [ht] at hv
  cases r with
  | none => simp at hv
  | some v =>
    simp only [Option.map_some, Option.some.injEq] at hv
    refine ⟨v, t, hr, hv, ?_, ?_⟩
    · exact
        { seed := Refine.Prepare.shakeRefines_seedBytes xof hX'
          twiddle := Refine.Spectrum.twiddleTable_close
          selfadj := Refine.Spectrum.selfadjConsts_eq
          phase_bounded := Refine.Tree.phaseTable_bounded
          projection := DirectTables.codeTables_projection
          phase_eq := fun _ => rfl
          rotation := DirectTables.codeTables_rotation
          slope_words := DirectTables.codeTables_slope_words
          slope_one := DirectTables.codeTables_slope_one
          encoded := hE
          matching := hM
          key := hK
          hash_ok := hH
          prepared := ht }
    · intro s hs
      have hd : Spec.Storage.decode (Refine.bytesOf s.val) = some t := by
        rw [hs, hv]; exact Math.Storage.decode_encode t hG.in_range hG.compact_eq
      exact Refine.from_prepared_rawFG s t hd

/-- `prepare_signerSetup` with a decoded key for the returned bytes (the shape used by
`theorem5_direct_rust`: `∀ s, s.val = v.val → from_prepared s = ok (some key)`). -/
theorem prepare_signerSetup_key (xof : Spec.Expand.Xof) (hX : Spec.DirectSigner.ShakeRefines xof)
    (raw : Slice Std.U8) {n : ℕ} {f g F G : KeyDomain.Poly n}
    {h : Fin n → ℕ}
    (hE : KeyDomain.Encoded n (Spec.DirectSigner.bytesOf raw.val) f g F)
    (hM : KeyDomain.Matching n f g h) (hK : KeyDomain.KeyCond n f g F G)
    (hH : KeyDomain.storedHash n (Spec.DirectSigner.bytesOf raw.val) =
      xof (KeyDomain.encodePublic (KeyDomain.logn n) (List.ofFn h)) 64) :
    ∃ v t key, preparation.prepare_key_q64 raw = ok (some v) ∧
      Spec.DirectSigner.bytesOf v.val = Storage.encode t ∧
      (∀ s : Slice Std.U8, s.val = v.val → signing.SigningKey.from_prepared s = ok (some key)) ∧
      Spec.DirectSigner.KeyView key t ∧ Refine.RawFG key t ∧
      Math.SignerSetup xof Refine.Prepare.codeTables Refine.Tree.projectionTable
        Spec.DirectSigner.directCodeTables true
        (Spec.DirectSigner.bytesOf raw.val) f g F G h t := by
  obtain ⟨v, t, hr, hv, hS, hk⟩ := prepare_signerSetup xof hX raw hE hM hK hH
  obtain ⟨key, hkey, hV, hR⟩ := hk v.slice rfl
  refine ⟨v, t, key, hr, hv, fun s hs => ?_, hV, hR, hS⟩
  have : s = v.slice := Slice.ext s v.slice hs
  rw [this]; exact hkey

end FalconQ64.Refine.DirectSetup
