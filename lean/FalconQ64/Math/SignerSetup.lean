/-
The one hypothesis bundle of the signing theorems. Theorem `thm:online-majorant` (`Math/CenterError.lean`) and the
word-range theorems (`Math/WordRange.lean`) assume `SignerSetup`; it is discharged once for
the code's tables.

Fields: the public-table certificates of key expansion (Theorem `thm:admission`: `TwiddleClose`, the reference
constants of the self-adjoint transform, `PhaseBounded`, phase words from the projection words `P`), the signer's tables `S` (`S.slope` certified with `P`
by `ProjectionWitness`, every slope a 96-bit word, `S.sine` by `Cert.Online.RotationClose`),
a correct encoding of a private key with public key `h` (`Matching`) satisfying `KeyCond` (the key
domain of Theorem `thm:admission`), the key-registration assumption `hash_ok` (the stored 64-byte hash is
SHAKE256 of the encoded `h`; the expansion copies it without checking it, and the signer hashes
it into every message digest), and the expansion output `prepare … = some t` (Algorithm `alg:expand` = Rust
`prepare_key_q64`; the code uses `compact = true`).
The projection factor of the tree is fixed: `κ = Cert.Projection.kappaTrue S.slope` (for the code's
tables this is `Refine.Tree.kappaCode`, definitionally, since `codeTables.slope = slopeTable`).

For the code all fields are discharged by: `Refine.Spectrum.twiddleTable_close`,
`Refine.Spectrum.selfadjConsts_eq`, `Refine.Tree.phaseTable_bounded`, `phaseTable = phaseOf projectionTable` (rfl),
`ProjectionWitness projectionTable codeTables.slope`, `Refine.FixedLimb.tables_words`,
`Refine.DirectTables.codeTables_rotation`, `Refine.DirectTables.codeTables_slope_one`.

Derived here: `prepare_eq_t1Rec` (the record is Theorem `thm:admission`'s `t1Rec`, so `t.roots` are the
roots of `keySpectrum` and `root_weighted_error` applies to them) and `SignerSetup.guarantee`
(Theorem `thm:admission`'s `Guarantee` for `t` with `κ = kappaTrue S.slope`), both from public key-expansion
theorems only.
-/
import FalconQ64.Math.Theorem1
import FalconQ64.Spec.Walk
import FalconQ64.Spec.Fixed
import FalconQ64.Cert.Online
import FalconQ64.Cert.Projection

namespace FalconQ64.Math

open FalconQ64.Spec FalconQ64.Spec.Expand FalconQ64.Spec.Storage FalconQ64.Cert.Twiddle
open FalconQ64.Spec.KeyDomain (Poly Encoded Matching KeyCond fieldLen storedHash encodePublic logn)
open FalconQ64.Math.Theorem1 (SeedBytes PhaseBounded PhaseClose Guarantee t1Rec)

/-- The hypotheses of the signing theorems. -/
structure SignerSetup (xof : Xof) (tabs : Expand.Tables) (P : ℕ → ℤ) (S : Spec.Walk.Tables)
    (compact : Bool) {n : ℕ} (raw : List ℕ) (f g F G : Poly n) (h : Fin n → ℕ)
    (t : ExpandedKey) : Prop where
  seed : SeedBytes xof
  twiddle : TwiddleClose tabs.twiddle
  /-- The constants of the self-adjoint transform of `A` are the reference constants. -/
  selfadj : tabs.selfadj = Math.SelfAdjoint.refConsts
  phase_bounded : PhaseBounded tabs.phase
  projection : Cert.Projection.ProjectionWitness P S.slope
  phase_eq : ∀ i, tabs.phase i = Expand.phaseOf P i
  rotation : Cert.Online.RotationClose S.sine
  slope_words : ∀ j, Spec.Fixed.InWord (S.slope j)
  /-- At degree four the stored slope is `−1` (online.tex), so the degree-four correction
  rounds only the final product. -/
  slope_one : S.slope 1 = -2 ^ 64
  encoded : Encoded n raw f g F
  matching : Matching n f g h
  key : KeyCond n f g F G
  hash_ok : storedHash n raw = xof (encodePublic (logn n) (List.ofFn h)) 64
  prepared : Expand.prepare xof tabs compact raw = some t

variable {xof : Xof} {tabs : Expand.Tables} {P : ℕ → ℤ} {S : Spec.Walk.Tables} {compact : Bool}
  {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ} {t : ExpandedKey}

/-- The expanded record is Theorem `thm:admission`'s `t1Rec` (roots of `keySpectrum`, leaves and nodes of
`buildLayout`). -/
theorem SignerSetup.prepare_eq_t1Rec (hS : SignerSetup xof tabs P S compact raw f g F G h t) :
    t = t1Rec tabs compact f g F G h (storedHash n raw) (expansionSeed xof raw (fieldLen n)) := by
  obtain ⟨-, -, hf8, hg8⟩ := Theorem1.t1_encoded_facts xof hS.seed hS.encoded
  have h1 := hS.prepared
  rw [Theorem1.t1_prepare_eq xof tabs compact hS.encoded,
    Theorem1.t1_expand_eq tabs hS.twiddle hS.selfadj hS.phase_bounded compact f g F G h hS.matching hS.key
      hf8 hg8 _ _] at h1
  exact (Option.some.inj h1).symm

/-- The phase words are within `3u/4` of the fixed projection factors `kappaTrue S.slope`. -/
theorem SignerSetup.phase_close (hS : SignerSetup xof tabs P S compact raw f g F G h t) :
    PhaseClose tabs.phase (Cert.Projection.kappaTrue S.slope) := by
  intro i h1 h2
  have hc := Cert.Projection.phase_close P S.slope hS.projection i h1 h2
  have hk := (Cert.Projection.projection_close P S.slope hS.projection i h1 h2).2
  refine ⟨?_, hk⟩
  rw [hS.phase_eq i]
  unfold Cert.Projection.kappaTrue at hc hk ⊢
  have : (Expand.phaseOf P i : ℝ) = (Cert.Projection.phase64 (P i) : ℝ) := rfl
  rw [this]
  have hu : (1 : ℝ) / 2 ^ 66 + 1 / 2 ^ 65 = 3 / 4 * Math.Spectrum.u := by
    unfold Math.Spectrum.u; norm_num
  linarith [hc, hu.le, hu.ge]

/-- Theorem `thm:admission`'s guarantee for the record `t`, with `κ = kappaTrue S.slope`. -/
theorem SignerSetup.guarantee (hS : SignerSetup xof tabs P S compact raw f g F G h t) :
    Guarantee (Cert.Projection.kappaTrue S.slope) compact f g F G h (storedHash n raw)
      (expansionSeed xof raw (fieldLen n)) t := by
  obtain ⟨t', ht', hG⟩ := Theorem1.theorem1 xof hS.seed tabs hS.twiddle hS.selfadj hS.phase_bounded
    (Cert.Projection.kappaTrue S.slope) hS.phase_close compact hS.encoded hS.matching hS.key
  have : t' = t := Option.some.inj (ht'.symm.trans hS.prepared)
  exact this ▸ hG

/-- The degree of the record. -/
theorem SignerSetup.logn_eq (hS : SignerSetup xof tabs P S compact raw f g F G h t) :
    t.logn = KeyDomain.logn n := hS.guarantee.logn_eq

end FalconQ64.Math
