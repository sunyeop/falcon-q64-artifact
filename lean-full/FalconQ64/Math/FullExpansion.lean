/-
Full paper b4413e1, Theorems 1 and 3 together. The domain is the one in
the expansion theorem. In particular the validity of the copied public-key
hash is used only when we instantiate the signing experiment.
-/
import FalconQ64.Math.FullExpansionLevelSetup

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion

open FalconQ64.Spec FalconQ64.Spec.KeyDomain FalconQ64.Spec.Expand
open FalconQ64.Spec.Storage (ExpandedKey)
open FalconQ64.Math.Theorem1 (SeedBytes)

variable {xof : Xof} {tabs : Tables} {P : ℕ → ℤ} {S : Spec.Walk.Tables}
  {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {t : ExpandedKey}

/-- Theorem 3 with no public-hash assumption. The expansion calls the XOF
only at length 40, so the other length requested by the setup record can be
filled independently for this purely numerical theorem. -/
theorem theorem3 (hX : SeedBytes xof) (hc : CertifiedTables tabs P S)
    (hE : Encoded n raw f g F) (hu : UnitModQ f) (hK : KeyCond n f g F G)
    (hp : prepare xof tabs true raw = some t) : CenterEstimate S t f g F G := by
  obtain ⟨_, hs⟩ := auxiliary_setup hX hc hE hu hK hp
  exact Level.setup_centers hs

/-- Theorems 1 and 3 from the same input key, using one expanded record.
In particular success of expansion is a conclusion of this theorem. -/
theorem admission_and_centers (hX : SeedBytes xof) (hc : CertifiedTables tabs P S)
    (hE : Encoded n raw f g F) (hu : UnitModQ f) (hK : KeyCond n f g F G) :
    ∃ t, Admission xof tabs (Cert.Projection.kappaTrue S.slope) raw f g F G t ∧
      CenterEstimate S t f g F G := by
  have hm := Math.Gram.matching_publicKey f g ((unit_iff_slots hE.deg f).mp hu)
  obtain ⟨_, _, hf, hg⟩ := Theorem1.t1_encoded_facts xof hX hE
  have hp := (Theorem1.t1_prepare_eq xof tabs true hE).trans
    (Theorem1.t1_expand_eq tabs hc.twiddle hc.selfadj hc.phase_bounded true
      f g F G _ hm hK hf hg _ _)
  obtain ⟨_, hs⟩ := auxiliary_setup hX hc hE hu hK hp
  obtain ⟨t, ht⟩ := theorem1 hX hc.twiddle hc.selfadj hc.phase_bounded hs.phase_close hE hu hK
  exact ⟨t, ht, theorem3 hX hc hE hu hK ht.prepared⟩

end FalconQ64.Math.FullExpansion
