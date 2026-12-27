/-
The matrix certificate of Appendix D belongs to the same admitted
record and parsed key as the extracted preparation and signing
functions. No randomness law is needed for these deterministic
bounds. A reader must deliver the specified input bytes.
-/
import FalconQ64.Math.FullExpansionFactor
import FalconQ64.Refine.FullExpansionNode

set_option autoImplicit false
open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.FullExpansion
open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.KeyDomain
open FalconQ64.Spec.DirectSigner (prepXof directCodeTables)
open FalconQ64.Math.FullExpansion (UnitModQ Admission Traversal)
open FalconQ64.Refine.FullRust (KeyInput install)
open FalconQ64.Math.FullExpansion.Factor (Certificate)

variable {X : List ℕ → ℕ → ℕ} {n : ℕ} {f g F G : Poly n}

/-- The original tree result with the factor certificate for its own expanded key. -/
theorem ExternalPrefix.tree_with_factors (hx : ExternalPrefix X) (raw : Slice Std.U8)
    (he : Encoded n (bytesOf raw.val) f g F) (hu : UnitModQ f) (hk : KeyCond n f g F G) :
    ∃ a bytes k,
      Admission (prepXof X) Prepare.codeTables Refine.Tree.kappaCode (bytesOf raw.val) f g F G a ∧
      CodeSuccess raw n a bytes k ∧ prepareAndRead raw = ok (some k) ∧
      Roots k a f g F G ∧ Nodes k a f g F G ∧ Widths k a f g ∧
      Traversal directCodeTables a f g F G ∧ ExecutableEstimate k a f g F G ∧
      Certificate directCodeTables a f g F G := by
  obtain ⟨a, bytes, k, ha, hc, hr, hroot, hnodes, hw, ht, hm⟩ := hx.tree raw he hu hk
  have hf := ha.factor_certificate (Prepare.shakeRefines_seedBytes (prepXof X) hx.refines)
    code_certified he hu hk
  exact ⟨a, bytes, k, ha, hc, hr, hroot, hnodes, hw, ht, hm, hf⟩

theorem ExternalPrefix.install_with_factors (hx : ExternalPrefix X) (x : KeyInput n X) :
    let k := install hx.refines x
    Registered x k ∧ Certificate directCodeTables k.mathKey.t x.f x.g x.F x.G := by
  have h := hx.installed x
  exact ⟨h, h.installed.admission.factor_certificate
    (Prepare.shakeRefines_seedBytes (prepXof X) hx.refines) code_certified x.encoded x.unit x.conditions⟩

open FalconQ64.Spec.Walk FalconQ64.Spec.WalkSampler
open FalconQ64.Spec.DirectSigner (streamDelivers resOf)
open FalconQ64.Refine.WalkCandidate (candPath)
open FalconQ64.Refine.WalkTotal (coordinates writes)

/-- The root error estimate on the centers underlying this sample_pair result,
including a result for which the integer-part range check failed. -/
theorem ExternalPrefix.observed_with_factors (hx : ExternalPrefix X) (x : KeyInput n X) :
    let k := install hx.refines x
    let t := k.mathKey.t
    ∀ (z0 z1 : Slice Std.I16) (buf : Slice signing.fixed.TreeWord)
      (reader : shake.Shake256Reader) (u : List ℕ),
      z0.length = t.n → z1.length = t.n →
      (∀ j, |resOf z0 j| ≤ 6144 ∧ |resOf z1 j| ≤ 6144) →
      buf.length = 2 * t.n → u.length = directStreamLen t.n → streamDelivers reader u →
      let tg : Target := ⟨resOf z0, resOf z1⟩
      let zs := candPath directCodeTables t tg u
      let z := fun i => zs.getD i 0
      ∃ machine s result,
        drive (Spec.Fixed.fixedArith directCodeTables t) t.n tg
          (directDraw (Storage.degreeOf t.logn) t.leaves) (directStart u) = .ok machine zs s ∧
        signing.sample_pair k.runtimeKey z0 z1 buf reader = ok result ∧
        (result.1, coordinates t.n result.2.1 result.2.2.1) = writes t machine zs ∧
        Real.sqrt (∑ i ∈ Finset.range (2 * n),
          (((machine.centers t.n).getD i 0 : ℝ) / 2 ^ 64 -
            (cIdeal (Math.Walk.idealTreeOf x.f x.g x.F x.G) n tg z).getD i 0) ^ 2 /
              storedSigma t i ^ 2) ≤ Math.FullExpansion.Factor.topBound directCodeTables t n
                (leafLevel n) tg z := by
  intro k t z0 z1 buf reader u h0 h1 hr hb hu hs tg zs z
  obtain ⟨hi, hf⟩ := hx.install_with_factors x
  obtain ⟨_, _, _, _, _, _, _, hm⟩ := hi.machine
  obtain ⟨m, s, r, hdrive, hcen, hok, hwr, _⟩ := hm z0 z1 buf reader u h0 h1 hr hb hu hs
  refine ⟨m, s, r, hdrive, hok, hwr, ?_⟩
  change m.centers t.n = cFx directCodeTables t tg z at hcen
  rw [hcen]
  exact (hf.on_top tg z).2

end FalconQ64.Refine.FullExpansion
