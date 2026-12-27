/-
Shared inputs for expansion and the signing traversal. These records
precede the numerical estimates so that the level proof and its
callers use the same key, seed function and tables.
-/
import FalconQ64.Math.FullExpansionAdmission
import FalconQ64.Math.CenterError

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion

open FalconQ64.Spec FalconQ64.Spec.KeyDomain FalconQ64.Spec.Expand
open FalconQ64.Spec.Storage (ExpandedKey)
open FalconQ64.Math.Theorem1 (SeedBytes PhaseBounded)
open FalconQ64.Math.CenterError (centerDisp aTable bTable)

/-- The public numerical tables, independent of the key and its hash. -/
structure CertifiedTables (tabs : Tables) (P : ℕ → ℤ) (S : Spec.Walk.Tables) : Prop where
  twiddle : Cert.Twiddle.TwiddleClose tabs.twiddle
  selfadj : tabs.selfadj = Math.SelfAdjoint.refConsts
  phase_bounded : PhaseBounded tabs.phase
  projection : Cert.Projection.ProjectionWitness P S.slope
  phase_eq : ∀ i, tabs.phase i = Expand.phaseOf P i
  rotation : Cert.Online.RotationClose S.sine
  slope_words : ∀ j, Spec.Fixed.InWord (S.slope j)
  slope_one : S.slope 1 = -2 ^ 64

/-- The witnesses precede both universal quantifiers. Integer histories are
unrestricted, including those outside the support of either leaf sampler. -/
def CenterEstimate (S : Spec.Walk.Tables) (t : ExpandedKey)
    {n : ℕ} (f g F G : Poly n) : Prop :=
  ∃ (b : ℝ) (a : ℕ → ℝ), 0 ≤ b ∧ (∀ i, 0 ≤ a i) ∧ b ≤ bTable n ∧
    ∑ i ∈ Finset.range (2 * n), a i ≤ aTable n ∧
    ∀ (tg : Spec.Walk.Target) (z : Spec.Walk.History),
      centerDisp S t (Math.Walk.idealTreeOf f g F G) n tg z ≤ b +
        ∑ i ∈ Finset.range (2 * n), a i * Spec.Walk.stdResidual S t tg z i ^ 2

variable {xof : Xof} {tabs : Tables} {P : ℕ → ℤ} {S : Spec.Walk.Tables}
  {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {t : ExpandedKey}

/-- Registration of the public-key hash is the additional premise for
using the actual XOF in a signing experiment. -/
theorem signer_setup (hX : SeedBytes xof) (hc : CertifiedTables tabs P S)
    (hE : Encoded n raw f g F) (hu : UnitModQ f) (hK : KeyCond n f g F G)
    (hp : prepare xof tabs true raw = some t)
    (hH : storedHash n raw = xof (encodePublic (logn n) (List.ofFn (publicKey n f g))) 64) :
    SignerSetup xof tabs P S true raw f g F G (publicKey n f g) t :=
  ⟨hX, hc.twiddle, hc.selfadj, hc.phase_bounded, hc.projection, hc.phase_eq,
    hc.rotation, hc.slope_words, hc.slope_one, hE,
    Math.Gram.matching_publicKey f g ((unit_iff_slots hE.deg f).mp hu), hK, hH, hp⟩

/-- An auxiliary extension of the 40-byte seed function for the numerical
center lemma, whose statement carries the older signing setup. It is never
used as a SHAKE implementation or in the signing experiment. -/
private def seedExtension (xof : Xof) (hash : List ℕ) : Xof :=
  fun m len => if len = 64 then hash else xof m len

private theorem prepare_seedExtension (xof : Xof) (hash : List ℕ)
    (tabs : Tables) (raw : List ℕ) :
    prepare (seedExtension xof hash) tabs true raw = prepare xof tabs true raw := by
  unfold prepare
  cases decodeInputs raw <;> rfl

/-- A fixed-target comparison can use any extension of the seed function.
For the actual signing experiment use `signer_setup` with the registered hash. -/
theorem auxiliary_setup (hX : SeedBytes xof) (hc : CertifiedTables tabs P S)
    (hE : Encoded n raw f g F) (hu : UnitModQ f) (hK : KeyCond n f g F G)
    (hp : prepare xof tabs true raw = some t) :
    ∃ xof' : Xof, SignerSetup xof' tabs P S true raw f g F G (publicKey n f g) t := by
  have hx : SeedBytes (seedExtension xof (storedHash n raw)) := hX
  exact ⟨_, signer_setup hx hc hE hu hK ((prepare_seedExtension _ _ _ _).trans hp) rfl⟩

end FalconQ64.Math.FullExpansion
