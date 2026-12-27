/-
The expansion wrapper itself is extracted Lean code. Its four outside
operations are default, update, finalize_xof and read. A contract at this
lower boundary suffices for the SHAKE premise used by Theorem 2.
-/
import FalconQ64.Spec.DirectSignerCommon

set_option autoImplicit false

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.FullExpansion

open falcon_scalar
open FalconQ64.Spec
open FalconQ64.Spec.DirectSigner (Streams)

variable {X : List ℕ → ℕ → ℕ}

/-- A single SHAKE absorption and the next external read. No hypothesis
on the extracted preparation wrapper or on the randomness of X. -/
def ExternalPrefix (X : List ℕ → ℕ → ℕ) : Prop :=
  ∃ h, shake.Shake256.Insts.CoreDefaultDefault.default = ok h ∧
    ∀ data : Slice Std.U8, ∃ h' r, shake.Shake256.update h data = ok h' ∧
      shake.Shake256.finalize_xof h' = ok r ∧
      Streams 1 r (X (DirectSigner.bytesOf data.val))

/-- An optional streaming contract for a SHAKE backend. The relation R
ties a backend state to an absorbed sequence of bytes. -/
def ExternalState (X : List ℕ → ℕ → ℕ) : Prop :=
  ∃ R : shake.Shake256 → List ℕ → Prop,
    (∃ h, shake.Shake256.Insts.CoreDefaultDefault.default = ok h ∧ R h []) ∧
    (∀ h m, R h m → ∀ data : Slice Std.U8, ∃ h', shake.Shake256.update h data = ok h' ∧
      R h' (m ++ DirectSigner.bytesOf data.val)) ∧
    (∀ h m, R h m → ∃ r, shake.Shake256.finalize_xof h = ok r ∧ ∀ k, Streams k r (X m))

theorem ExternalState.prefix (h : ExternalState X) : ExternalPrefix X := by
  obtain ⟨R, ⟨s, hs, h0⟩, hu, hf⟩ := h
  refine ⟨s, hs, fun data => ?_⟩
  obtain ⟨s', hu', h1⟩ := hu s [] h0 data
  obtain ⟨r, hf', hr⟩ := hf s' _ h1
  exact ⟨s', r, hu', hf', hr 1⟩

/-- For every const-generic output length, the array after the mutable
slice is written back contains exactly the named prefix. -/
theorem ExternalPrefix.refines (h : ExternalPrefix X) :
    DirectSigner.ShakeRefines (fun m n => SignLoop.prefixBytes (X m) n) := by
  obtain ⟨s, hs, hcall⟩ := h
  intro N data
  obtain ⟨s', r, hu, hf, hr⟩ := hcall data
  let a := Std.Array.repeat N 0#u8
  obtain ⟨r', out, hread, hlen, hbytes, _⟩ := hr a.to_slice
  have hN : a.to_slice.length = N.val := by simp [a, Std.Array.to_slice]
  rw [hN] at hlen hbytes
  refine ⟨a.from_slice out, ?_, ?_⟩
  · unfold preparation.shake
    simp only [hs, hu, hf, lift, bind_ok, Std.Array.to_slice_mut]
    change Aeneas.Std.bind (shake.Shake256Reader.read r a.to_slice)
      (fun z => ok (a.from_slice z.2)) = _
    rw [hread, bind_ok]
  · rw [Std.Array.from_slice_val _ _ (by rw [← Slice.length, hlen])]
    exact hbytes

end FalconQ64.Refine.FullExpansion
