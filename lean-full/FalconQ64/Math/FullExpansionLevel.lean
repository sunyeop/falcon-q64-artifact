/-
Theorem 3 and Appendix D.4–7 using the paper's level recurrences.
The record obtained by admission is shared by both tape layouts.
Numerical bounds do not require a distribution on the input bytes.
-/
import FalconQ64.Math.FullExpansionLevelTapes

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion

open FalconQ64.Spec.KeyDomain (Poly Encoded KeyCond)
open FalconQ64.Spec.Storage (ExpandedKey)
open FalconQ64.Math.FullExpansion.Level (Machine Shared Independent)
open FalconQ64.Math.Theorem1 (SeedBytes)

variable {n : ℕ} {f g F G : Poly n} {xof : Spec.Expand.Xof} {tabs : Spec.Expand.Tables}
  {P : ℕ → ℤ} {S : Spec.Walk.Tables} {raw : List ℕ} {t : ExpandedKey} {q : ℕ → ℝ}

/-- The new proof uses the same factors as the prepared key. In particular
the stored hash does not have to agree with a public-key hash to certify
the arithmetic at a fixed target. -/
theorem Admission.levels (ha : Admission xof tabs q raw f g F G t)
    (hx : SeedBytes xof) (hc : CertifiedTables tabs P S)
    (he : Encoded n raw f g F) (hu : UnitModQ f) (hk : KeyCond n f g F G) :
    Machine S t f g F G ∧ CenterEstimate S t f g F G ∧ Shared S t n ∧ Independent S t n := by
  have m := Level.admission_machine ha hx hc he hu hk
  exact ⟨m,m.ctx.theorem3,m.shared,m.independent⟩

/-- Preparation success and the level-based proof for every admissible
key. The support and fixed-word conclusions for the two layouts include
every candidate tape of the corresponding length. -/
theorem admission_and_levels (hx : SeedBytes xof) (hc : CertifiedTables tabs P S)
    (he : Encoded n raw f g F) (hu : UnitModQ f) (hk : KeyCond n f g F G) :
    ∃ t, Admission xof tabs (Cert.Projection.kappaTrue S.slope) raw f g F G t ∧
      Machine S t f g F G ∧ CenterEstimate S t f g F G ∧ Shared S t n ∧ Independent S t n := by
  have hm := Math.Gram.matching_publicKey f g ((unit_iff_slots he.deg f).mp hu)
  obtain ⟨_,_,hf,hg⟩ := Theorem1.t1_encoded_facts xof hx he
  have hp := (Theorem1.t1_prepare_eq xof tabs true he).trans
    (Theorem1.t1_expand_eq tabs hc.twiddle hc.selfadj hc.phase_bounded true
      f g F G _ hm hk hf hg _ _)
  obtain ⟨_,hs⟩ := auxiliary_setup hx hc he hu hk hp
  obtain ⟨a,ha⟩ := theorem1 hx hc.twiddle hc.selfadj hc.phase_bounded hs.phase_close he hu hk
  exact ⟨a,ha,ha.levels hx hc he hu hk⟩

end FalconQ64.Math.FullExpansion
