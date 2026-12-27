/-
Appendix D.3 in both translated Rust profiles. The node slice, gamma
word and correction are from the extracted signer. The bound concerns
the corresponding multiplier, including the reflected second tree.
-/
import FalconQ64.Math.FullExpansionNode
import FalconQ64.Refine.FullExpansionRoot
import FalconQ64.Refine.FixedBuffersInst

set_option autoImplicit false

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.FullExpansion

open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.KeyDomain
open FalconQ64.Spec.DirectSigner (prepXof directCodeTables)
open FalconQ64.Math.FullExpansion (UnitModQ Admission Traversal)
open FalconQ64.Refine.FullRust (KeyInput install)

variable {X : List ℕ → ℕ → ℕ} {n : ℕ} {f g F G : Poly n}
  {sk : Slice Std.U8} {t : Storage.ExpandedKey} {v : alloc.vec.Vec Std.U8} {key : signing.SigningKey}

private theorem index_word (i : ℕ) (hi : i ≤ 256) : ∃ x : Std.Usize, x.val = i := by
  exact ⟨UScalar.ofNatCore (ty := .Usize) i (by scalar_tac), by simp only [UScalar.ofNatCore_val_eq]⟩

/-- A returned slice supplies the words to the actual correction
routine at this node. Its real coefficients have the full-paper bounds. -/
structure Nodes (key : signing.SigningKey) (t : Storage.ExpandedKey) (f g F G : Poly n) : Prop where
  estimate : Math.FullExpansion.Node.All directCodeTables t f g F G
  access : ∀ (tree : Bool) (d p : ℕ), d < Spec.Walk.leafLevel n → p < 2 ^ d →
    let slot := if tree then 2 ^ d - 1 - p else p
    ∃ k : ℕ, ∃ node level : Std.Usize, ∃ cells : Slice Std.U8,
      d + k + 2 = t.logn ∧ n / 2 ^ d = 4 * 2 ^ k ∧
      node.val = p ∧ level.val = k + 2 ∧
      signing.SigningKey.node_multipliers key tree node level = ok cells ∧
      (∀ i < 2 ^ k, ∃ j : Std.Usize, ∃ w, j.val = i ∧ signing.fixed.gamma_word cells j = ok w ∧
        w.val = Spec.Walk.nodeWord t d slot i ∧
        Math.FullExpansion.Node.At directCodeTables t f g F G d slot i) ∧
      (∀ dst a : Slice signing.fixed.TreeWord, a.length = 2 * 2 ^ k → dst.length = 2 * 2 ^ k →
        ∃ out, signing.fixed.correct dst a cells = ok out ∧ out.length = 2 * 2 ^ k ∧
          ∀ i < 2 * 2 ^ k, FixedBuffers.twAt out i =
            Spec.Fixed.correct directCodeTables t (n / 2 ^ d) d slot (FixedBuffers.twAt a) i)

theorem CodeSuccess.nodes {xof : Expand.Xof}
    (hc : CodeSuccess sk n t v key) (hx : Prepare.ShakeRefines xof)
    (he : Encoded n (bytesOf sk.val) f g F) (hu : UnitModQ f) (hk : KeyCond n f g F G)
    (ha : Admission xof Prepare.codeTables Refine.Tree.kappaCode (bytesOf sk.val) f g F G t) :
    Nodes key t f g F G := by
  have hm := ha.node_estimate (Prepare.shakeRefines_seedBytes xof hx) code_certified he hu hk
  refine ⟨hm, ?_⟩
  intro tree d p hd hp slot
  have hlog := ha.guarantee.logn_eq
  have hl : t.logn = 9 ∨ t.logn = 10 := ha.guarantee.in_range.1
  unfold logn at hlog
  unfold Spec.Walk.leafLevel at hd
  let k := t.logn - d - 2
  have hkd : d + k + 2 = t.logn := by unfold k; omega
  have hb : 2 ^ k ≤ 256 := le_trans (Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ))
    (by omega : k ≤ 8)) (by norm_num)
  have hp' : 2 ^ d ≤ 256 := le_trans (Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ))
    (by omega : d ≤ 8)) (by norm_num)
  have hs : slot < 2 ^ d := by unfold slot; split <;> omega
  have hn : n = 2 ^ t.logn := ha.degree.symm
  have hw : n / 2 ^ d = 4 * 2 ^ k := by
    rw [hn, Nat.pow_div (by omega) (by norm_num), show t.logn - d = 2 + k by omega, pow_add]
    rfl
  obtain ⟨node, hnode⟩ := index_word p (by omega)
  obtain ⟨level, hlevel⟩ := index_word (k + 2) (by omega)
  obtain ⟨cells, hcall, hlen, hword⟩ := DirectWalkAux.node_multipliers_spec key t hc.view
    ha.guarantee.in_range tree node level k d p hkd hp hnode hlevel
  refine ⟨k, node, level, cells, hkd, hw, hnode, hlevel, hcall, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, hj⟩ := index_word i (by omega)
    obtain ⟨w, hr, hv⟩ := FixedLimb.fixed_gamma_word_spec cells j (by omega)
    rw [hj] at hv
    exact ⟨j, w, hj, hr, hv.trans (hword i hi), hm.each d slot i hd hs (by omega)⟩
  · intro dst a h₁ h₂
    have hpar : 2 ^ k = 1 ∨ 2 ^ k % 2 = 0 := by
      cases k with
      | zero => left; rfl
      | succ k => right; rw [pow_succ]; omega
    rw [hw]
    exact FixedBuffers.correct_ok dst a cells t d slot (2 ^ k) hb hpar h₁ h₂ hlen hword

/-- A single expanded key witnesses the actual root, internal and
leaf routines, the all-history comparison and the observed traversal. -/
theorem ExternalPrefix.tree (hx : ExternalPrefix X) (raw : Slice Std.U8)
    (he : Encoded n (bytesOf raw.val) f g F) (hu : UnitModQ f) (hk : KeyCond n f g F G) :
    ∃ a bytes k,
      Admission (prepXof X) Prepare.codeTables Refine.Tree.kappaCode (bytesOf raw.val) f g F G a ∧
      CodeSuccess raw n a bytes k ∧ prepareAndRead raw = ok (some k) ∧
      Roots k a f g F G ∧ Nodes k a f g F G ∧ Widths k a f g ∧
      Traversal directCodeTables a f g F G ∧ ExecutableEstimate k a f g F G := by
  obtain ⟨a, bytes, k, ha, hc, hr, hroot, hw, ht, hm⟩ := hx.both_tables raw he hu hk
  exact ⟨a, bytes, k, ha, hc, hr, hroot,
    hc.nodes (xof := prepXof X) hx.refines he hu hk ha, hw, ht, hm⟩

theorem ExternalPrefix.install_tree (hx : ExternalPrefix X) (x : KeyInput n X) :
    let k := install hx.refines x
    Registered x k ∧ Roots k.runtimeKey k.mathKey.t x.f x.g x.F x.G ∧
      Nodes k.runtimeKey k.mathKey.t x.f x.g x.F x.G ∧ Widths k.runtimeKey k.mathKey.t x.f x.g := by
  obtain ⟨hi, hr, hw⟩ := hx.install_tables x
  obtain ⟨bytes, hc⟩ := hi.installed.code
  exact ⟨hi, hr, hc.nodes (xof := prepXof X) hx.refines x.encoded x.unit x.conditions
    hi.installed.admission, hw⟩

end FalconQ64.Refine.FullExpansion
