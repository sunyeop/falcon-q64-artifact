/-
Install the very record returned by the two Rust key preparation routines.
The public polynomial is computed from f and g. Its stored hash is checked
as a registration premise, separate from numerical admission.
-/
import FalconQ64.Refine.FullExpansion
import FalconQ64.Refine.RustExecution

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust

open Aeneas Aeneas.Std Result
open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.KeyDomain
open FalconQ64.Spec.DirectSigner (ShakeRefines prepXof directCodeTables)
open FalconQ64.Math.FullExpansion (Admission UnitModQ CenterEstimate)
open RustForgery (PreparedKey)

variable {n : ℕ} {X : List ℕ → ℕ → ℕ}

/-- The full paper's input key and registration conditions. In particular
there is no premise that a numerical test or key expansion succeeded. -/
structure KeyInput (n : ℕ) (X : List ℕ → ℕ → ℕ) where
  raw : Slice Std.U8
  f : Poly n
  g : Poly n
  F : Poly n
  G : Poly n
  encoded : Encoded n (bytesOf raw.val) f g F
  unit : UnitModQ f
  conditions : KeyCond n f g F G
  hash : storedHash n (bytesOf raw.val) =
    prepXof X (encodePublic (logn n) (List.ofFn (publicKey n f g))) 64

/-- A single mathematical record and runtime key are used for the
expansion, parser, center estimate, and both signing experiments. -/
structure Installed (x : KeyInput n X) (k : PreparedKey n) : Prop where
  admission : Admission (prepXof X) Prepare.codeTables Refine.Tree.kappaCode
    (bytesOf x.raw.val) x.f x.g x.F x.G k.mathKey.t
  code : ∃ v, FullExpansion.CodeSuccess x.raw n k.mathKey.t v k.runtimeKey
  centers : CenterEstimate directCodeTables k.mathKey.t x.f x.g x.F x.G
  input : k.mathKey.raw = bytesOf x.raw.val
  polynomials : k.mathKey.f = x.f ∧ k.mathKey.g = x.g ∧
    k.mathKey.F = x.F ∧ k.mathKey.G = x.G ∧ k.mathKey.h = publicKey n x.f x.g

theorem install_exists (hP : ShakeRefines (prepXof X)) (x : KeyInput n X) :
    ∃ k : PreparedKey n, Installed x k := by
  obtain ⟨t, v, key, ha, hc, he⟩ := FullExpansion.theorem123 (xof := prepXof X) hP x.raw
    x.encoded x.unit x.conditions
  have setup := Math.FullExpansion.signer_setup
    (Prepare.shakeRefines_seedBytes (prepXof X) hP) FullExpansion.code_certified
    x.encoded x.unit x.conditions ha.prepared x.hash
  let mk : Math.ForgeryBound.ReturnedKey n :=
    ⟨_, _, _, _, _, _, x.f, x.g, x.F, x.G, _, t, setup⟩
  exact ⟨⟨mk, key, rfl, hc.view, hc.raw_fg⟩, ha, ⟨v, hc⟩, he, rfl,
    rfl, rfl, rfl, rfl, rfl⟩

noncomputable def install (hP : ShakeRefines (prepXof X)) (x : KeyInput n X) : PreparedKey n :=
  (install_exists hP x).choose

theorem install_spec (hP : ShakeRefines (prepXof X)) (x : KeyInput n X) :
    Installed x (install hP x) :=
  (install_exists hP x).choose_spec

/-- The entry point and the reader refer to the same key used by trial. -/
theorem key_entry (hP : ShakeRefines (prepXof X)) (x : KeyInput n X) :
    ∃ v, preparation.prepare_key_q64 x.raw = ok (some v) ∧
      bytesOf v.val = Storage.encode (install hP x).mathKey.t ∧
      signing.SigningKey.from_prepared v.slice = ok (some (install hP x).runtimeKey) := by
  obtain ⟨v, hc⟩ := (install_spec hP x).code
  exact ⟨v, hc.allocated, hc.bytes, hc.reader v.slice rfl⟩

end FalconQ64.Refine.FullRust
