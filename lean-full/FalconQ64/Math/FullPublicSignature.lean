/-
Public equations read from the encoded key and the signature in
Appendix F. This is a check of the signing format and its three gates.
It is independent of a private basis and of a particular verifier
implementation.
-/
import FalconQ64.Math.FullExpansionPublic
import FalconQ64.Math.FullSignature

set_option autoImplicit false

namespace FalconQ64.Math.FullPublicSignature

open FalconQ64.Spec FalconQ64.Spec.Output
open FalconQ64.Spec.KeyDomain (Poly logn field publicKey nttSlot)
open FalconQ64.Math.Gram (fwdIter invIter)
open FalconQ64.Math.Output.Aux
open FalconQ64.Math.FullIdeal (Basis Xof Pair Verify recover)
open FalconQ64.Math.QueryRetry.Decoder (ofTarget)

variable {n : ℕ}

/-- Read the little-endian slots and apply the normalized inverse
transform to recover the public polynomial. -/
def slot (n : ℕ) (pk : List ℕ) (i : Fin n) : ℕ := field (pk.drop 1) 14 i.val

def decodeKey (n : ℕ) (pk : List ℕ) : Fin n → ZMod 12289 :=
  fun i => (2 : ZMod 12289)⁻¹ ^ logn n *
    invIter 12289 (modQ.root : ZMod 12289) n (logn n)
      (ext (fun j : Fin n => (slot n pk j : ZMod 12289))) i.val

def KeyBytes (n : ℕ) (pk : List ℕ) : Prop :=
  (n = 512 ∨ n = 1024) ∧ pk.length = 1 + 14 * n / 8 ∧
  pk.head? = some (logn n) ∧ (∀ b ∈ pk, b < 256) ∧ ∀ i, slot n pk i < 12289

def Request (x : Pair) : Prop :=
  x.2.length < 256 ∧ (∀ b ∈ x.1, b < 256) ∧ ∀ b ∈ x.2, b < 256

theorem encoded (hn : n = 512 ∨ n = 1024) (b : Basis n) : KeyBytes n b.pk := by
  refine ⟨hn, FullExpansion.Public.length hn _ _, ?_,
    FullExpansion.Public.bytes hn _ _, ?_⟩
  · rw [Basis.pk, FullExpansion.Public.layout hn]
    rfl
  · intro i
    rw [slot, Basis.pk, FullExpansion.Public.decode hn]
    exact ZMod.val_lt _

theorem inverse_slots (hn : n = 512 ∨ n = 1024) (pk : List ℕ)
    (h : Fin n → ZMod 12289)
    (hh : ∀ i, (slot n pk i : ZMod 12289) = nttSlot n h i) :
    decodeKey n pk = h := by
  obtain ⟨d, rfl, _, hd⟩ := Output.pow_of_hn n hn
  have hQ : modQ = modQ ∨ modQ = modP := .inl rfl
  have := prime_fact modQ hQ
  have he : ext (fun j : Fin (2 ^ d) => (slot (2 ^ d) pk j : ZMod 12289)) =
      fwdIter modQ.Q (modQ.root : ZMod modQ.Q) (2 ^ d) d (ext h) := by
    funext p
    rw [fwdIter_ext _ _ (root_pow modQ hQ) d hd]
    unfold ext
    split_ifs with hp
    · exact (hh ⟨p, hp⟩).trans (nttSlot_eq_evS d hd h ⟨p, hp⟩)
    · rfl
  funext i
  rw [decodeKey, logn, Nat.log2_two_pow, he,
    invIter_fwdIter _ _ (root_pow modQ hQ) d hd d le_rfl _ (by
      intro p hp
      unfold ext
      rw [dite_eq_right (by omega)])]
  simp only [ext, dite_eq_left i.isLt, ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ (two_ne modQ hQ), one_pow, one_mul]

theorem slots_unique (hn : n = 512 ∨ n = 1024) (pk : List ℕ) :
    ∃! h : Fin n → ZMod 12289, ∀ i, (slot n pk i : ZMod 12289) = nttSlot n h i := by
  obtain ⟨h, hh⟩ := FullReconstruction.public_polynomial hn (slot n pk)
  exact ⟨h, hh, fun u hu =>
    (inverse_slots hn pk u hu).symm.trans (inverse_slots hn pk h hh)⟩

theorem key_eq (hn : n = 512 ∨ n = 1024) {b : Basis n} {h : Fin n → ZMod 12289}
    (hh : b.PublicEquations h) : decodeKey n b.pk = h := by
  apply inverse_slots hn
  intro i
  rw [slot, Basis.pk, FullExpansion.Public.decode hn, hh.slots]

/-- The context length is encoded after the raw-message domain byte. -/
def representative (X : Xof) (pk : List ℕ) (x : Pair) : List ℕ :=
  SignLoop.prefixBytes (X (SignLoop.prefixBytes (X pk) 64 ++ [0, x.2.length] ++ x.2 ++ x.1)) 64

/-- The hash target, signed coefficients, reconstructed first vector
and the canonical padded encoding use only public data. -/
def verify (n : ℕ) (X : Xof) : Verify := fun pk x sig =>
  let r := (sig.drop 1).take DirectSigner.saltLen
  let deg := Storage.degreeOf (logn n)
  KeyBytes n pk ∧ Request x ∧ (∀ b ∈ sig, b < 256) ∧ r.length = DirectSigner.saltLen ∧
    ∃ (c : Fin n → Fin 12289) (s₂ : Poly n),
      SignLoop.hashToPointUnbounded n (X (r ++ representative X pk x)) = some (ofTarget c) ∧
      FullSignature.decode n sig = some (List.ofFn s₂) ∧
      paperGates deg (List.ofFn (recover (decodeKey n pk) c s₂)) (List.ofFn s₂) = true ∧
      sig = sigHeader (logn n) :: r ++ encodePaper (List.ofFn s₂) (encCapacity deg)

theorem verify_iff {pk : List ℕ} {x : Pair} (hk : KeyBytes n pk) (hx : Request x)
    (X : Xof) (sig : List ℕ) :
    verify n X pk x sig ↔ FullAccepted.Valid (decodeKey n pk) X (representative X pk x) sig := by
  let r := (sig.drop 1).take DirectSigner.saltLen
  constructor
  · rintro ⟨_, _, hb, hr, c, v, he, _, hg, eq⟩
    refine FullAccepted.valid_of_encoding hk.1 hr ?_ he ⟨v, hg, eq⟩
    intro b h
    exact hb b (List.mem_of_mem_drop (List.mem_of_mem_take h))
  · rintro ⟨_, hb, hr, c, he, v, hg, eq⟩
    refine ⟨hk, hx, hb, hr, c, v, he, ?_, hg, eq⟩
    exact (congrArg (FullSignature.decode n) eq).trans
      (FullSignature.decode_roundtrip r hr _ v hg)

theorem registered (hn : n = 512 ∨ n = 1024) {b : Basis n} {h : Fin n → ZMod 12289}
    (hh : b.PublicEquations h) {x : Pair} (hx : Request x) (X : Xof) (sig : List ℕ) :
    verify n X b.pk x sig ↔ FullAccepted.Valid h X (b.representative X x) sig := by
  rw [verify_iff (encoded hn b) hx, key_eq hn hh]
  rfl

end FalconQ64.Math.FullPublicSignature
