/-
Full Appendix A.3–5 on the admitted record itself. In particular, the
leaf proof takes eta_A from the self-adjoint transform and uses the
smaller bound 1086u for the final relative standard-deviation error.
-/
import FalconQ64.Math.FullExpansionWidths
import FalconQ64.Math.FullExpansionTraversal

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion

open FalconQ64.Spec FalconQ64.Spec.KeyDomain
open FalconQ64.Spec.Tree (buildLayout treeDegree)
open FalconQ64.Math.Spectrum (etaA slotDiag keySpectrum)
open FalconQ64.Spec.Walk (stepSlot storedSigma)
open FalconQ64.Math.IdealGeometry (stepSigma ig_stepSlot_lt)

variable {n : ℕ} {f g F G : Poly n}

namespace Precision

/-- Take the absolute self-adjoint bound straight to a relative bound,
using the actual lower bound on every slot. -/
theorem diagonal (T : Spec.Spectrum.Table126) (hk : KeyCond n f g F G)
    (j : ℕ) (hj : j < n / 2) :
    |((keySpectrum T f g F G).diagonal.getD j 0 : ℝ) / 2 ^ 64 - slotDiag f g j| ≤
      etaA n * slotDiag f g j := by
  have he : (keySpectrum T f g F G).diagonal.getD j 0 =
      Math.Spectrum.gramWords Math.SelfAdjoint.refConsts f g j :=
    (Math.Spectrum.keySpectrumD_parts T _ f g F G j hj).1
  rw [he]
  apply le_trans (Math.Spectrum.diagClose_gramWords _ Math.SelfAdjoint.refConsts_close hk j hj)
  rw [etaA, div_mul_eq_mul_div, le_div_iff₀ (Math.Spectrum.aMin_pos n)]
  exact mul_le_mul_of_nonneg_left (Math.Spectrum.slotDiag_bounds hk j hj).1
    (Math.Spectrum.dAMax_nonneg n)

theorem means (hk : KeyCond n f g F G) :
    (∑ i ∈ Finset.range (n / 2), slotDiag f g i) ≤ ((n / 2 : ℕ) : ℝ) * 16823 ∧
    (∑ i ∈ Finset.range (n / 2), (12289 : ℝ) ^ 2 / slotDiag f g i) ≤
      ((n / 2 : ℕ) : ℝ) * 16823 := by
  constructor
  · exact (Math.Spectrum.sum_slotDiag_le hk).trans
      (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
  · have h := Math.Spectrum.sum_inv_slotDiag hk
    unfold Math.Spectrum.IOne Math.Spectrum.halfN Math.Spectrum.qR at h
    rw [le_div_iff₀ (by positivity)] at h
    simp_rw [div_eq_mul_one_div ((12289 : ℝ) ^ 2)]
    rw [← Finset.mul_sum, mul_comm]
    exact h

/-- For each of the n leaves, the absolute stored-word error divides
by the corresponding nonzero ideal width. -/
theorem leaf_layout (compact : Bool) (T : Spec.Spectrum.Table126) (ht : Cert.Twiddle.TwiddleClose T)
    (phase : ℕ → ℤ) (hk : KeyCond n f g F G) (i : ℕ) (hi : i < n) :
    |2 ^ 64 / ((buildLayout phase compact (keySpectrum T f g F G).diagonal).leaves.getD i 0 : ℝ) /
      idealLeafSigma (slotDiag f g) n i - 1| < 1086 * uT := by
  obtain ⟨L, hN, _, hlog, h1, h9, hnL⟩ := te_deg_facts n hk.deg
  have ha : ∀ j < n / 2, 0 < slotDiag f g j := fun j hj =>
    (Math.Spectrum.aMin_pos n).trans_le (Math.Spectrum.slotDiag_bounds hk j hj).1
  obtain ⟨hs, hr⟩ := means hk
  obtain ⟨hlen, had⟩ := Theorem1.t1_diag_facts T ht f g F G hk
  have hdiag := diagonal T hk
  have hh := every_level hk.deg L hlog.ge
  rw [hN] at ha hs hr hlen hdiag hh
  push_cast at hs hr
  let p := if i < 2 ^ L then i else n - 1 - i
  have hp : p < 2 ^ L := by
    dsimp [p]
    split <;> omega
  have hD := idealLevel_bounds _ L ha hs hr L le_rfl p hp
  rw [Nat.div_self (by positivity)] at hD
  simp only [Nat.cast_one, one_mul] at hD
  have h0 := eta_nonneg n
  have hl : etaA n ≤ 1 / 2 ^ 50 :=
    (eta_bounds hk.deg).2.1.trans ((eta_le hk.deg).trans (by norm_num [uT]))
  have hx := tree_error phase (if compact then 1 else 0) L h1 h9 _ ha hs hr _
    (by simp [hlen]) (te_cur_admitted _ had)
    _ h0 hl (fun j hj => by rw [te_root_cur _ had]; exact hdiag j hj) L le_rfl p hp
  obtain ⟨hleft, hright⟩ := paired_widths hk.deg hD.1 hD.2 hh.1 hh.2 hx
  have hspec := buildLayout_leaf phase compact _ L hlen p hp
  dsimp only at hspec
  rw [← hnL] at hspec
  have hid : idealLeaf (slotDiag f g) (n/2) p = idealLevel (slotDiag f g) (2 ^ L) L p := by
    rw [idealLeaf, hlog, hN]
  by_cases h : i < 2 ^ L
  · have he : p = i := ite_eq_left h
    rw [idealLeafSigma, ite_eq_left (by omega), ← he, hid, hspec.1]
    exact hleft
  · have he : p = n - 1 - i := ite_eq_right h
    have hpi : n - 1 - p = i := by omega
    rw [idealLeafSigma, ite_eq_right (by omega), ← he, hid, ← hpi, hspec.2]
    exact hright

/-- The packed layout is the one used by the current Rust key expansion. -/
theorem leaf (T : Spec.Spectrum.Table126) (ht : Cert.Twiddle.TwiddleClose T)
    (phase : ℕ → ℤ) (hk : KeyCond n f g F G) (i : ℕ) (hi : i < n) :
    |2 ^ 64 / ((buildLayout phase true (keySpectrum T f g F G).diagonal).leaves.getD i 0 : ℝ) /
      idealLeafSigma (slotDiag f g) n i - 1| < 1086 * uT :=
  leaf_layout true T ht phase hk i hi

end Precision

variable {xof : Expand.Xof} {tabs : Expand.Tables} {P : ℕ → ℤ} {S : Walk.Tables}
  {raw : List ℕ} {t : Storage.ExpandedKey} {κ : ℕ → ℝ}

/-- The table and the Appendix A.5 relative error on the exact expanded
record returned for this input. -/
theorem Admission.precision (ha : Admission xof tabs κ raw f g F G t)
    (hx : Theorem1.SeedBytes xof) (hc : CertifiedTables tabs P S)
    (he : Encoded n raw f g F) (hu : UnitModQ f) (hk : KeyCond n f g F G)
    (i : ℕ) (hi : i < n) :
    127/100 < (2 : ℝ) ^ 64 / t.leaves.getD i 0 ∧
    (2 : ℝ) ^ 64 / t.leaves.getD i 0 < 1821/1000 ∧
    |2 ^ 64 / (t.leaves.getD i 0 : ℝ) / idealLeafSigma (slotDiag f g) n i - 1| < 1086 * uT := by
  have hr := ha.leaf_range i hi
  have hd : Spec.Storage.degreeOf (logn n) = treeDegree n := by
    rcases he.deg with h | h <;> rw [h] <;> decide +kernel
  rw [hd] at hr
  obtain ⟨h1, h2⟩ := Precision.strict_range hk.deg hr.1 hr.2
  refine ⟨h1, h2, ?_⟩
  have hm := Math.Gram.matching_publicKey f g ((unit_iff_slots he.deg f).mp hu)
  obtain ⟨_, _, hf, hg⟩ := Theorem1.t1_encoded_facts xof hx he
  have hp := ha.prepared
  rw [Theorem1.t1_prepare_eq _ _ _ he, Theorem1.t1_expand_eq tabs hc.twiddle hc.selfadj
    hc.phase_bounded true f g F G _ hm hk hf hg] at hp
  rw [← Option.some.inj hp]
  exact Precision.leaf tabs.twiddle hc.twiddle tabs.phase hk i hi

/-- The same bound holds in sampling order on every one of the 2n visits. -/
theorem Admission.step_precision (ha : Admission xof tabs κ raw f g F G t)
    (hx : Theorem1.SeedBytes xof) (hc : CertifiedTables tabs P S)
    (he : Encoded n raw f g F) (hu : UnitModQ f) (hk : KeyCond n f g F G)
    (i : ℕ) (hi : i < 2 * n) :
    127/100 < storedSigma t i ∧ storedSigma t i < 1821/1000 ∧
    |storedSigma t i / stepSigma f g i - 1| < 1086 * uT := by
  unfold storedSigma
  rw [ha.degree]
  exact ha.precision hx hc he hu hk _ (ig_stepSlot_lt _ _ (by have := hk.deg; omega) hi)

end FalconQ64.Math.FullExpansion
