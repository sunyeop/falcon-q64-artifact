/-
The same tree is accepted, read from bytes, and used by the extracted
traversal and the level analysis. This gives the intermediate word
bounds even when the public integer-part check reports failure.
-/
import FalconQ64.Math.FullExpansionLevelTargets
import FalconQ64.Refine.FullPreparation

set_option autoImplicit false
open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.FullExpansion

open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.KeyDomain FalconQ64.Spec.Walk FalconQ64.Spec.WalkSampler
open FalconQ64.Spec.DirectSigner (directCodeTables prepXof streamDelivers resOf)
open FalconQ64.Math.FullExpansion (UnitModQ Admission CenterEstimate)
open FalconQ64.Math.FullExpansion.Level (Machine Agreement Shared Independent Both)
open FalconQ64.Refine.FullRust (KeyInput install)
open FalconQ64.Refine.WalkCandidate (candPath)
open FalconQ64.Refine.WalkTotal (coordinates writes)

variable {X : List ℕ → ℕ → ℕ} {n : ℕ} {f g F G : Poly n}

/-- Every input with centered residues and the prescribed number of
bytes yields the exact output, number of draws, temporary bounds and
unread suffix on this key. No distributional assumption is needed. -/
def ObservedLevels (key : signing.SigningKey) (t : Storage.ExpandedKey) (n : ℕ) : Prop :=
  ∀ (z0 z1 : Slice Std.I16) (buf : Slice signing.fixed.TreeWord)
    (reader : shake.Shake256Reader) (u rest : List ℕ),
    z0.length = t.n → z1.length = t.n →
    (∀ j, |resOf z0 j| ≤ 6144 ∧ |resOf z1 j| ≤ 6144) →
    buf.length = 2 * t.n → u.length = directStreamLen t.n → streamDelivers reader (u ++ rest) →
    let tg : Target := ⟨resOf z0, resOf z1⟩
    let zs := candPath directCodeTables t tg u
    ∃ out s r z0' z1' buf' reader',
      Agreement directCodeTables t n tg
        (directDraw (Storage.degreeOf t.logn) t.leaves) (directStart (u ++ rest)) s out zs ∧
      s.stream = rest ∧
      signing.sample_pair key z0 z1 buf reader = ok (r, z0', z1', buf', reader') ∧
      streamDelivers reader' rest ∧ buf'.length = buf.length ∧
      z0'.length = z0.length ∧ z1'.length = z1.length ∧
      (r, coordinates t.n z0' z1') = writes t out zs

/-- The word estimates and level recurrences use the same four
polynomials and the same parsed tree as the signing call. -/
structure Levels (key : signing.SigningKey) (t : Storage.ExpandedKey) (f g F G : Poly n) :
    Prop where
  machine : Machine directCodeTables t f g F G
  centers : CenterEstimate directCodeTables t f g F G
  shared : Shared directCodeTables t n
  independent : Independent directCodeTables t n
  hashed : ∀ (salt : List ℕ) (read : ℕ → ℕ), SignLoop.HashTerminates t.n read →
    ∃ st, (SignLoop.hashToPointUnbounded t.n read).map (DirectSigner.signTargetAt t salt) =
      some st ∧ Both directCodeTables t n st
  observed : ObservedLevels key t n

theorem CodeSuccess.levels {raw : Slice Std.U8} {t : Storage.ExpandedKey}
    {v : alloc.vec.Vec Std.U8} {key : signing.SigningKey}
    (hc : CodeSuccess raw n t v key) (hp : ExternalPrefix X)
    (he : Encoded n (bytesOf raw.val) f g F) (hu : UnitModQ f) (hk : KeyCond n f g F G)
    (ha : Admission (prepXof X) Prepare.codeTables Refine.Tree.kappaCode
      (bytesOf raw.val) f g F G t) : Levels key t f g F G := by
  have hx := Prepare.shakeRefines_seedBytes (prepXof X) hp.refines
  obtain ⟨m, hcen, hs, hi⟩ := ha.levels hx code_certified he hu hk
  refine ⟨m, hcen, hs, hi, fun salt _ ht => m.attempt salt ht, ?_⟩
  obtain ⟨_, hS⟩ := Math.FullExpansion.auxiliary_setup hx code_certified he hu hk ha.prepared
  intro z0 z1 buf reader u rest h0 h1 hr hb hu hread tg zs
  let I : WalkTotal.Input t := ⟨key, z0, z1, buf, hc.view, h0, h1, hr, hb⟩
  obtain ⟨out, s, r, z0', z1', buf', reader', hag, ht, hrun, hrest, hbuf, hz0, hz1, hw⟩ :=
    WalkTotal.sample_pair_levels hS I reader u rest hu hread
  rw [ha.degree] at hag
  exact ⟨out, s, r, z0', z1', buf', reader', hag, ht, hrun, hrest, hbuf, hz0, hz1, hw⟩

/-- All valid keys, including those without the public-hash agreement
that will be required when the key is registered for signing. -/
theorem ExternalPrefix.tree_with_levels (hp : ExternalPrefix X) (raw : Slice Std.U8)
    (he : Encoded n (bytesOf raw.val) f g F) (hu : UnitModQ f) (hk : KeyCond n f g F G) :
    ∃ t v key, Admission (prepXof X) Prepare.codeTables Refine.Tree.kappaCode
      (bytesOf raw.val) f g F G t ∧ CodeSuccess raw n t v key ∧
      prepareAndRead raw = ok (some key) ∧ Levels key t f g F G := by
  obtain ⟨t, v, key, ha, hc, hr, _⟩ := hp.preparation.valid raw f g F G he hu hk
  exact ⟨t, v, key, ha, hc, hr, hc.levels hp he hu hk ha⟩

theorem ExternalPrefix.install_levels (hp : ExternalPrefix X) (x : KeyInput n X) :
    let k := install hp.refines x
    Levels k.runtimeKey k.mathKey.t x.f x.g x.F x.G := by
  have hi := FullRust.install_spec hp.refines x
  obtain ⟨_, hc⟩ := hi.code
  exact hc.levels hp x.encoded x.unit x.conditions hi.admission

end FalconQ64.Refine.FullExpansion
