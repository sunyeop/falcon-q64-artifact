/-
Theorems 1–3 of the full paper instantiated with the current extracted
tables and functions. Both Rust feature builds compile this source.
-/
import FalconQ64.Math.FullExpansion
import FalconQ64.Refine.FullExpansionCode
import FalconQ64.Refine.DirectTables
import FalconQ64.Spec.DirectCodeCommon

set_option autoImplicit false

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.FullExpansion

open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.KeyDomain
open FalconQ64.Spec.DirectSigner (directCodeTables)
open FalconQ64.Math.FullExpansion (UnitModQ Admission CertifiedTables CenterEstimate)
open FalconQ64.Refine.Prepare (ShakeRefines codeTables)

/-- Discharge every numerical table assumption using the extracted constants. -/
theorem code_certified :
    CertifiedTables codeTables Refine.Tree.projectionTable directCodeTables :=
  ⟨Refine.Spectrum.twiddleTable_close, Refine.Spectrum.selfadjConsts_eq,
    Refine.Tree.phaseTable_bounded, DirectTables.codeTables_projection,
    fun _ => rfl, DirectTables.codeTables_rotation, DirectTables.codeTables_slope_words,
    DirectTables.codeTables_slope_one⟩

variable {xof : Expand.Xof} {n : ℕ} {f g F G : Poly n}

/-- The same record whose bytes are produced by both preparation entries
and parsed by the reader satisfies the expansion bounds and the center
estimate for all targets and all integer histories. -/
theorem theorem123 (hX : ShakeRefines xof) (raw : Slice Std.U8)
    (hE : Encoded n (bytesOf raw.val) f g F) (hu : UnitModQ f) (hK : KeyCond n f g F G) :
    ∃ t v key,
      Admission xof codeTables Refine.Tree.kappaCode (bytesOf raw.val) f g F G t ∧
      CodeSuccess raw n t v key ∧ CenterEstimate directCodeTables t f g F G := by
  obtain ⟨t, v, key, ha, hs⟩ := theorem2_valid hX raw hE hu hK
  exact ⟨t, v, key, ha, hs, Math.FullExpansion.theorem3 (Prepare.shakeRefines_seedBytes _ hX)
    code_certified hE hu hK ha.prepared⟩

/-- At registration, the copied hash must be the correct one. This is
the additional condition that exposes the signer setup for later theorems. -/
theorem registered (hX : ShakeRefines xof) (raw : Slice Std.U8)
    (hE : Encoded n (bytesOf raw.val) f g F) (hu : UnitModQ f) (hK : KeyCond n f g F G)
    (hH : storedHash n (bytesOf raw.val) =
      xof (encodePublic (logn n) (List.ofFn (publicKey n f g))) 64) :
    ∃ t v key, CodeSuccess raw n t v key ∧
      Math.SignerSetup xof codeTables Refine.Tree.projectionTable directCodeTables true
        (bytesOf raw.val) f g F G (publicKey n f g) t ∧
      CenterEstimate directCodeTables t f g F G := by
  obtain ⟨t, v, key, ha, hs, he⟩ := theorem123 hX raw hE hu hK
  exact ⟨t, v, key, hs, Math.FullExpansion.signer_setup (Prepare.shakeRefines_seedBytes _ hX)
    code_certified hE hu hK ha.prepared hH, he⟩

end FalconQ64.Refine.FullExpansion
