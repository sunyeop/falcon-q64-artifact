/-
Combine Theorems 1–3 with the actual sampler entry. The reader hypothesis
says which bytes are delivered. No distribution on those bytes and no
registration of the public hash are needed for the numerical statements.
-/
import FalconQ64.Refine.FullExpansionBoundary
import FalconQ64.Refine.WalkCenters

set_option autoImplicit false

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.FullExpansion

open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.KeyDomain FalconQ64.Spec.Walk FalconQ64.Spec.WalkSampler
open FalconQ64.Spec.DirectSigner (directCodeTables streamDelivers resOf)
open FalconQ64.Math.FullExpansion (UnitModQ Admission Traversal)
open FalconQ64.Math.CenterError (bTable aTable)
open FalconQ64.Refine.WalkCandidate (candPath)
open FalconQ64.Refine.WalkTotal (coordinates centerBound writes)

variable {X : List ℕ → ℕ → ℕ} {n : ℕ} {f g F G : Poly n}

/-- The all-integer assertion and the observed traversal use the very same
coefficients. The runtime key is already fixed. Even a failing return is
related to the writes on its unmasked integer history. -/
def ExecutableEstimate (key : signing.SigningKey) (t : Storage.ExpandedKey)
    (f g F G : Poly n) : Prop :=
  ∃ (b : ℝ) (a : ℕ → ℝ), 0 ≤ b ∧ (∀ i, 0 ≤ a i) ∧ b ≤ bTable n ∧
    (∑ i ∈ Finset.range (2 * n), a i) ≤ aTable n ∧
    (∀ (tg : Target) (z : History), centerBound n t (Math.Walk.idealTreeOf f g F G)
      tg z (cFx directCodeTables t tg z) b a) ∧
    ∀ (z0 z1 : Slice Std.I16) (buf : Slice signing.fixed.TreeWord)
      (reader : shake.Shake256Reader) (u : List ℕ),
      z0.length = t.n → z1.length = t.n →
      (∀ j, |resOf z0 j| ≤ 6144 ∧ |resOf z1 j| ≤ 6144) →
      buf.length = 2 * t.n → u.length = directStreamLen t.n → streamDelivers reader u →
      let tg : Target := ⟨resOf z0, resOf z1⟩
      let zs := candPath directCodeTables t tg u
      ∃ machine s result,
        drive (Spec.Fixed.fixedArith directCodeTables t) t.n tg
          (directDraw (Storage.degreeOf t.logn) t.leaves) (directStart u) = .ok machine zs s ∧
        machine.centers t.n = cFx directCodeTables t tg (fun i => zs.getD i 0) ∧
        signing.sample_pair key z0 z1 buf reader = ok result ∧
        (result.1, coordinates t.n result.2.1 result.2.2.1) = writes t machine zs ∧
        centerBound n t (Math.Walk.idealTreeOf f g F G) tg (fun i => zs.getD i 0)
          (machine.centers t.n) b a

theorem CodeSuccess.executable {xof : Expand.Xof} {sk : Slice Std.U8}
    {t : Storage.ExpandedKey} {v : alloc.vec.Vec Std.U8} {key : signing.SigningKey}
    (hc : CodeSuccess sk n t v key) (hx : Prepare.ShakeRefines xof)
    (he : Encoded n (bytesOf sk.val) f g F) (hu : UnitModQ f) (hk : KeyCond n f g F G)
    (ha : Admission xof Prepare.codeTables Refine.Tree.kappaCode (bytesOf sk.val) f g F G t) :
    ExecutableEstimate key t f g F G := by
  obtain ⟨_, hs⟩ := Math.FullExpansion.auxiliary_setup
    (Prepare.shakeRefines_seedBytes _ hx) code_certified he hu hk ha.prepared
  obtain ⟨b, a, hb, hat, hbt, hsum, hall, hcode⟩ := WalkTotal.sample_pair_centers hs
  refine ⟨b, a, hb, hat, hbt, hsum, hall, ?_⟩
  intro z0 z1 buf r u h0 h1 hr hbuf hlu hru
  let I : WalkTotal.Input t := ⟨key, z0, z1, buf, hc.view, h0, h1, hr, hbuf⟩
  obtain ⟨machine, s, hd, hm, ho, hbnd⟩ := hcode I r u hlu hru
  unfold WalkTotal.observe at ho
  split at ho
  · rename_i hresult
    exact ⟨machine, s, hresult.choose, hd, hm, hresult.choose_spec, Option.some.inj ho, hbnd⟩
  · contradiction

/-- The concrete key from the allocating routine is parsed, can be
recreated in a fresh workspace, and drives the runtime sampling theorem. -/
theorem ExternalPrefix.rust_centers (hx : ExternalPrefix X) (sk : Slice Std.U8)
    (he : Encoded n (bytesOf sk.val) f g F) (hu : UnitModQ f) (hk : KeyCond n f g F G) :
    ∃ t v key,
      Admission (fun m k => SignLoop.prefixBytes (X m) k) Prepare.codeTables
        Refine.Tree.kappaCode (bytesOf sk.val) f g F G t ∧
      CodeSuccess sk n t v key ∧ prepareAndRead sk = ok (some key) ∧
      Traversal directCodeTables t f g F G ∧ ExecutableEstimate key t f g F G := by
  obtain ⟨t, v, key, ha, hc, hw, hread, _⟩ := hx.valid_key sk he hu hk
  exact ⟨t, v, key, ha, hc, hread, hw,
    hc.executable (xof := fun m k => SignLoop.prefixBytes (X m) k) hx.refines he hu hk ha⟩

end FalconQ64.Refine.FullExpansion
