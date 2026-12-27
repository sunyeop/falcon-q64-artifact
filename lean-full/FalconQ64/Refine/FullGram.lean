import FalconQ64.Math.FullGramPrepare
import FalconQ64.Refine.FullExpansionBoundary

/-!
# Appendix A.2 for the extracted preparation and reader

This is the reverse implication on arbitrary secret-key bytes. The reader
claim concerns the bytes returned by the allocating preparation call. The
parser of arbitrary expanded bytes does not itself check a determinant.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.FullExpansion

open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.KeyDomain
open FalconQ64.Math.FullExpansion (keyBytes keyBytes_eq)
open FalconQ64.Math.Gram (Accepted prepare_iff_accepted)
open FalconQ64.Refine.Prepare (codeTables WorkOK)

variable {X : List ℕ → ℕ → ℕ} {raw : Slice Std.U8}
variable {v : alloc.vec.Vec Std.U8} {key : signing.SigningKey}

/-- Every successful allocating preparation produces a readable record.
Its recovered integer polynomials, public key, determinant and norm are the
ones from `Accepted.recovery`. No validity hypothesis on `raw` is imposed. -/
theorem ExternalPrefix.accepted (hx : ExternalPrefix X)
    (h : preparation.prepare_key_q64 raw = ok (some v)) :
    ∃ (n : ℕ) (f g F G : Poly n) (t : Storage.ExpandedKey) (k : signing.SigningKey),
      Accepted (fun m k => SignLoop.prefixBytes (X m) k) codeTables true (bytesOf raw.val) f g F G t ∧
      CodeSuccess raw n t v k ∧ prepareAndRead raw = ok (some k) := by
  obtain ⟨r, hr, hm, -⟩ := hx.all_inputs raw
  have er := Result.ok_injective (hr.symm.trans h)
  subst r
  change some (bytesOf v.val) =
    (Expand.prepare (fun m k => SignLoop.prefixBytes (X m) k) codeTables true (bytesOf raw.val)).map Storage.encode at hm
  obtain ⟨t, ht, ht'⟩ := Option.map_eq_some_iff.mp hm.symm
  obtain ⟨n, f, g, F, G, ha⟩ := (prepare_iff_accepted (tabs := codeTables)
    (StorageAux.bytesOf_lt raw.val)
    Refine.Spectrum.selfadjConsts_eq Tree.phaseTable_bounded).mp ht
  have hs := Prepare.shakeRefines_seedBytes (fun m k => SignLoop.prefixBytes (X m) k) hx.refines
  have hd : Storage.decode (bytesOf v.slice.val) = some t := by
    change Storage.decode (bytesOf v.val) = some t
    rw [← ht', ha.decode hs Tree.phaseTable_bounded]
  obtain ⟨k, hk, hv, hf⟩ := from_prepared_rawFG v.slice t hd
  refine ⟨n, f, g, F, G, t, k, ha, ⟨h, ht'.symm, ?_, ?_, hv, hf,
    into_same (xof := fun m k => SignLoop.prefixBytes (X m) k) hx.refines raw
      ha.recovery.encoded t ht v ht'.symm⟩, ?_⟩
  · rw [← StorageAux.bytesOf_length, ← ht',
      Math.Storage.encode_length t (ha.in_range hs Tree.phaseTable_bounded),
      ha.logn_eq, ha.compact_eq]
    exact keyBytes_eq ha.recovery.encoded.deg
  · intro s hs'
    rw [Slice.ext s v.slice hs']
    exact hk
  · unfold prepareAndRead
    rw [h, bind_ok]
    exact hk

/-- On the composed call there is no extra rejection or execution error
in the reader. Failure is exactly the mathematical expansion's `none`. -/
theorem ExternalPrefix.read_all_inputs (hx : ExternalPrefix X) (raw : Slice Std.U8) :
    ∃ r, prepareAndRead raw = ok r ∧
      (r = none ↔ Expand.prepare (fun m k => SignLoop.prefixBytes (X m) k) codeTables true (bytesOf raw.val) = none) ∧
      ∀ k, r = some k → ∃ (n : ℕ) (f g F G : Poly n) (t : Storage.ExpandedKey)
          (v : alloc.vec.Vec Std.U8),
        Accepted (fun m k => SignLoop.prefixBytes (X m) k) codeTables true (bytesOf raw.val) f g F G t ∧
        CodeSuccess raw n t v k := by
  obtain ⟨r, hr, -, hn⟩ := hx.all_inputs raw
  cases r with
  | none =>
    refine ⟨none, ?_, ⟨fun _ => hn.mp rfl, fun _ => rfl⟩, fun _ h => by contradiction⟩
    unfold prepareAndRead
    rw [hr, bind_ok]
  | some v =>
    obtain ⟨n, f, g, F, G, t, k, ha, hc, hk⟩ := hx.accepted hr
    refine ⟨some k, hk, ?_, ?_⟩
    · exact ⟨fun he => by contradiction, fun he => by cases hn.mpr he⟩
    · rintro k' h
      cases h
      exact ⟨n, f, g, F, G, t, v, ha, hc⟩

/-- Explicit integer equation for the same record and the same runtime key
as the extracted calls. Only success of preparation followed by parsing
and the external SHAKE contract are assumed. -/
theorem ExternalPrefix.read_ntru (hx : ExternalPrefix X)
    (h : prepareAndRead raw = ok (some key)) :
    ∃ (n : ℕ) (f g F G : Poly n) (t : Storage.ExpandedKey) (v : alloc.vec.Vec Std.U8),
      CodeSuccess raw n t v key ∧ Encoded n (bytesOf raw.val) f g F ∧
      Matching n f g (publicKey n f g) ∧
      (∀ i, |G i| ≤ 127) ∧ negMul f G - negMul g F = qConst n ∧
      sqNorm f + sqNorm g ≤ (Sstar : ℤ) ∧
      t.f = List.ofFn f ∧ t.bigF = List.ofFn F ∧
      t.h = (List.ofFn (publicKey n f g)).map Storage.hStored := by
  obtain ⟨r, hr, -, hs⟩ := hx.read_all_inputs raw
  obtain ⟨n, f, g, F, G, t, v, ha, hc⟩ := hs key (Result.ok_injective (hr.symm.trans h))
  have a := ha.recovery
  refine ⟨n, f, g, F, G, t, v, hc, a.encoded, a.matching, a.G_small, a.ntru, a.norm_le, ?_⟩
  rw [ha.record]
  exact ⟨rfl, rfl, rfl⟩

/-- The caller-buffer entry has the same reverse implication. `WorkOK` is
the workspace invariant supplied by the extracted workspace constructor.
The initialized prefix is identical to the allocating call's actual bytes. -/
theorem ExternalPrefix.accepted_into (hx : ExternalPrefix X)
    {out out' : Slice Std.U8} {w w' : preparation.ExpandWorkspace} (hw : WorkOK w)
    (h : preparation.prepare_key_q64_into raw out w = ok (true, out', w')) :
    ∃ (n : ℕ) (f g F G : Poly n) (t : Storage.ExpandedKey)
        (v : alloc.vec.Vec Std.U8) (k : signing.SigningKey),
      Accepted (fun m k => SignLoop.prefixBytes (X m) k) codeTables true (bytesOf raw.val) f g F G t ∧
      CodeSuccess raw n t v k ∧ prepareAndRead raw = ok (some k) ∧
      out'.val.take (keyBytes n) = v.val ∧
      out'.val.drop (keyBytes n) = out.val.drop (keyBytes n) ∧ out'.length = out.length := by
  obtain ⟨r, hr, hp⟩ := exists_ok_of_spec
    (Prepare.prepare_key_q64_into_spec (fun m k => SignLoop.prefixBytes (X m) k) hx.refines raw out w hw)
  have er := Result.ok_injective (hr.symm.trans h)
  subst r
  unfold Prepare.IntoPost at hp
  obtain ⟨hlen, hp⟩ := hp
  cases hd : Expand.decodeInputs (bytesOf raw.val) with
  | none => simp [hd] at hp
  | some D =>
    rw [hd] at hp
    dsimp only at hp
    split_ifs at hp with hsize
    · simp at hp
    obtain ⟨vopt, hv, -, hn⟩ := hx.all_inputs raw
    cases vopt with
    | none =>
      have he : Expand.prepare (fun m k => SignLoop.prefixBytes (X m) k) codeTables true (bytesOf raw.val) = none := hn.mp rfl
      have hs := hp.2.1.mp rfl
      simp [he] at hs
    | some v =>
      obtain ⟨n, f, g, F, G, t, k, ha, hc, hk⟩ := hx.accepted hv
      have he := Math.Theorem1.decodeInputs_of_encoded ha.recovery.encoded
      rw [he] at hd
      cases hd
      simp only [not_or, not_lt, not_not] at hsize
      have hout : keyBytes n ≤ out.length := by
        rw [← keyBytes_eq ha.recovery.encoded.deg]
        exact hsize.1
      obtain ⟨o, w₁, ho, -, ht, hd⟩ := hc.into out w hw hsize.2 hout
      have eq := Result.ok_injective (ho.symm.trans h)
      cases eq
      exact ⟨n, f, g, F, G, t, v, k, ha, hc, hk, ht, hd, hlen⟩

end FalconQ64.Refine.FullExpansion
