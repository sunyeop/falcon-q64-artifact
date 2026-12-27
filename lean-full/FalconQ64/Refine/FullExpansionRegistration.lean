/-
Corollary 1 at the registration boundary. Given just the external
generator operations and checks, construct a byte input with the SHAKE
hash of its encoded public key. The installed key uses those same bytes.
-/
import FalconQ64.Math.FullExpansionPublic
import FalconQ64.Refine.FullExpansionInstall

set_option autoImplicit false

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.FullExpansion

open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.KeyDomain
open FalconQ64.Spec.DirectSigner (prepXof)
open FalconQ64.Math.FullExpansion (FixedGenerator GeneratorChecks)
open FalconQ64.Refine.FullRust (KeyInput install)

variable {X : List ℕ → ℕ → ℕ} {n : ℕ} {f g F G : Poly n}

/-- A public-key byte slice and the SHAKE output array are produced, not
assumed to exist. This application of the external contract is separate
from the 40-byte private seed used in the key expansion. -/
theorem ExternalPrefix.public_hash (hx : ExternalPrefix X)
    (hn : n = 512 ∨ n = 1024) (f g : Poly n) :
    ∃ (pub : Slice Std.U8) (arr : Std.Array Std.U8 64#usize),
      bytesOf pub.val = encodePublic (logn n) (List.ofFn (publicKey n f g)) ∧
      preparation.shake 64#usize pub = ok arr ∧
      bytesOf arr.val = prepXof X (bytesOf pub.val) 64 ∧
      (bytesOf arr.val).length = 64 ∧ (∀ b ∈ bytesOf arr.val, b < 256) := by
  have hsize : (encodePublic (logn n) (List.ofFn (publicKey n f g))).length ≤ 2 ^ 16 := by
    rw [Math.FullExpansion.Public.length hn]
    omega
  obtain ⟨pub, hpub⟩ := bytes_slice hsize (Math.FullExpansion.Public.bytes hn f g)
  obtain ⟨arr, ha, hv⟩ := hx.refines 64#usize pub
  have h64 : (64#usize : Std.Usize).val = 64 := by simp
  rw [h64] at hv
  refine ⟨pub, arr, hpub, ha, hv, ?_, StorageAux.bytesOf_lt _⟩
  rw [StorageAux.bytesOf_length]
  exact arr.property.trans h64

/-- Registration from the external generator tests alone. The hash,
its input, the encoded secret, the matching polynomials and the runtime
key are determined by this one construction. -/
theorem ExternalPrefix.generated (hx : ExternalPrefix X) (hg : GeneratorChecks f g F G) :
    ∃ (x : KeyInput n X) (pub : Slice Std.U8) (arr : Std.Array Std.U8 64#usize),
      x.f = f ∧ x.g = g ∧ x.F = F ∧ x.G = G ∧
      bytesOf pub.val = encodePublic (logn n) (List.ofFn (publicKey n f g)) ∧
      preparation.shake 64#usize pub = ok arr ∧
      bytesOf arr.val = prepXof X (bytesOf pub.val) 64 ∧
      bytesOf x.raw.val = Math.FullExpansion.Secret.encode f g F (bytesOf arr.val) ∧
      Registered x (install hx.refines x) ∧
      bytesOf (install hx.refines x).runtimeKey.hashed_public.val = bytesOf arr.val := by
  obtain ⟨pub, arr, hp, hs, hv, hl, hb⟩ := hx.public_hash hg.degree f g
  have hgen : FixedGenerator f g F G (bytesOf arr.val) := ⟨hg, hl, hb⟩
  obtain ⟨sk, hsk⟩ := encoded_slice hgen.encoded
  have he : Encoded n (bytesOf sk.val) f g F := hsk.symm ▸ hgen.encoded
  have hh : storedHash n (bytesOf sk.val) = bytesOf arr.val := by
    rw [hsk, Math.FullExpansion.Secret.hash_eq]
  let x : KeyInput n X := ⟨sk, f, g, F, G, he, hg.unit, hgen.conditions,
    by rw [hh, hv, hp]⟩
  have hi := hx.installed x
  refine ⟨x, pub, arr, rfl, rfl, rfl, rfl, hp, hs, hv, hsk, hi, ?_⟩
  obtain ⟨v, hc⟩ := hi.installed.code
  exact (hc.fields hi.installed.admission).2.2.1.trans hh

end FalconQ64.Refine.FullExpansion
