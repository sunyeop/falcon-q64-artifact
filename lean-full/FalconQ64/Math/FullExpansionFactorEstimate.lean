/-
Appendix D.3, equation on-close, for the whole expanded key and
every subtree. The result takes the same admission record as the
existing all-history comparison.
-/
import FalconQ64.Math.FullExpansionFactorScale
import FalconQ64.Math.FullExpansionLeaf
import FalconQ64.Math.FullExpansionPaperWidths

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion

open FalconQ64.Spec FalconQ64.Spec.KeyDomain
open FalconQ64.Spec.Tree (treeDegree isigmaScale)
open FalconQ64.Math.StoredTreeGain

noncomputable section

variable {n L k d p : ℕ} {f g F G : Poly n}
  {S : Spec.Walk.Tables} {t : Spec.Storage.ExpandedKey}

namespace Factor

def wordWidth (t : Storage.ExpandedKey) (i : ℕ) := (2 : ℝ) ^ 64 / (t.leaves.getD i 0 : ℝ)

def roundedWidth (f g : Poly n) (i : ℕ) :=
  let r := (2 : ℝ) ^ 64 / (isigmaScale (treeDegree n) : ℝ)
  if i < n / 2 then r / Real.sqrt (idealLeaf (Spectrum.slotDiag f g) (n / 2) i)
  else r * Real.sqrt (idealLeaf (Spectrum.slotDiag f g) (n / 2) (n - 1 - i)) / 12289

theorem roundedWidth_eq (f g : Poly n) (hd : 1 ≤ n) :
    roundedWidth f g = scaled (scaleFactor n) (idealSigma f g) := by
  have h := sg_sigmaSig_pos n hd
  funext i
  simp only [roundedWidth, scaled, scaleFactor, idealSigma, idealLeafSigma]
  split <;> field_simp

def wordWidths (t : Storage.ExpandedKey) (n L : ℕ) := widths (wordWidth t) n L

structure Estimate (S : Spec.Walk.Tables) (t : Storage.ExpandedKey)
    (f g F G : Poly n) (L : ℕ) : Prop where
  size : n = 2 ^ (L + 1)
  degree : t.n = n
  nodes : Node.All S t f g F G
  root : Root.Estimate t.roots f g F G
  words : ∀ i < n, Near (roundedWidth f g i) (wordWidth t i)
  recurrence : dStar S t f g F G L ≤ (1 + dStar S t f g F G L) * (Root.R n + Root.B n)
  bound : dStar S t f g F G L ≤ κ n
  inner : ∀ (b : Bool) (k d p : ℕ), k + d = L → p < 2 ^ d →
    Tight (scales (wordWidth t) n b k p) (subD S t f g F G b k d p) (ξ n)
  whole : Tight (wordWidths t n L) (wholeD S t f g F G L) (ξ n)

theorem estimate (hk : KeyCond n f g F G) (hn : n = 2 ^ (L + 1)) (ht : t.n = n)
    (ha : Node.All S t f g F G) (he : Root.Estimate t.roots f g F G)
    (hw : ∀ i < n, Near (roundedWidth f g i) (wordWidth t i)) : Estimate S t f g F G L := by
  have h (b : Bool) {k d p : ℕ} (hkd : k + d = L) (hp : p < 2 ^ d) (i : Slots k) :
      Near (scaleFactor n * σ f g b k p i) (scales (wordWidth t) n b k p i) := by
    have h' := hw _ (sg_slot_lt n L hn b k d p (visit k i) hkd hp (visit_lt k i))
    rw [roundedWidth_eq f g (by have := hk.deg; omega)] at h'
    exact h'
  refine ⟨hn, ht, ha, he, hw, maximum_step hk hn ha he, maximum_le hk hn ha he, ?_, ?_⟩
  · intro b k d p hkd hp
    exact (inner_ideal hk hn ha he b hkd hp).stored hk.deg (h b hkd hp)
  · apply (whole_ideal hk hn ha he).stored hk.deg
    intro i
    change Slots L ⊕ Slots L at i
    cases i with
    | inl i => exact h true (k := L) (d := 0) (p := 0) rfl (by decide) i
    | inr i => exact h false (k := L) (d := 0) (p := 0) rfl (by decide) i

theorem Estimate.inner_op (h : Estimate S t f g F G L)
    (b : Bool) (hkd : k + d = L) (hp : p < 2 ^ d) :
    let s := scales (wordWidth t) n b k p
    opNorm (rescale s s (subD S t f g F G b k d p)) ≤ ξ n :=
  (h.inner b k d p hkd hp).2.2

theorem Estimate.whole_op (h : Estimate S t f g F G L) :
    let s := wordWidths t n L
    opNorm (rescale s s (wholeD S t f g F G L)) ≤ ξ n :=
  h.whole.2.2

theorem Estimate.whole_gain (h : Estimate S t f g F G L) :
    Gain (wordWidths t n L) (wordWidths t n L) (wholeD S t f g F G L) (ξ n) :=
  h.whole.2.1.mono h.whole.2.2

end Factor

variable {xof : Expand.Xof} {tabs : Expand.Tables} {P : ℕ → ℤ}
  {raw : List ℕ} {t : Storage.ExpandedKey} {q : ℕ → ℝ}

theorem Admission.factors (ha : Admission xof tabs q raw f g F G t)
    (hx : Theorem1.SeedBytes xof) (hc : CertifiedTables tabs P S)
    (he : Encoded n raw f g F) (hu : UnitModQ f) (hk : KeyCond n f g F G)
    (hn : n = 2 ^ (L + 1)) : Factor.Estimate S t f g F G L := by
  refine Factor.estimate hk hn ha.degree (ha.node_estimate hx hc he hu hk)
    (ha.root_estimate hx hc he hu hk) ?_
  intro i hi
  rw [Factor.roundedWidth_eq f g (by omega)]
  obtain ⟨_, hs⟩ := auxiliary_setup hx hc he hu hk ha.prepared
  obtain ⟨h₁, _, _⟩ := ha.precision hx hc he hu hk i hi
  refine Factor.WidthRatios.near hk.deg ?_
    (mul_pos (Factor.scaleFactor_pos hk.deg) (ha.sigma_relative i hi).1)
    (lt_trans (by norm_num : (0 : ℝ) < 127 / 100) h₁)
  rw [hs.prepare_eq_t1Rec]
  exact Factor.leaf_ratios true tabs hs.twiddle hk i hi

end
end FalconQ64.Math.FullExpansion
