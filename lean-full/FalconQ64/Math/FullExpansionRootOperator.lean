/-
The exact diagonal-weighted Fourier inequality at the root, including
the case of a zero test vector. These are the weights before traversal
rounding. The signed words belong to the admitted expanded record.
-/
import FalconQ64.Math.FullExpansionRootBudget

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion

open FalconQ64.Spec FalconQ64.Spec.KeyDomain
open FalconQ64.Math.Spectrum

variable {n : ℕ} {f g F G : Poly n}

namespace Root

noncomputable def error (f g F G : Poly n) (words : List ℤ) (j : ℕ) : ℂ :=
  stored n words j - slotMult f g (crossPoly f g F G) j

theorem operator (hk : KeyCond n f g F G) (e x : ℕ → ℂ)
    (h : ∀ j < n / 2, slotDiag f g j / qR * ‖e j‖ ≤ R n) :
    (∑ j ∈ Finset.range (n / 2), slotDiag f g j * ‖x j * e j‖ ^ 2) ≤
      R n ^ 2 * ∑ j ∈ Finset.range (n / 2), qR ^ 2 / slotDiag f g j * ‖x j‖ ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hi := Finset.mem_range.mp hj
  have ha := (aMin_pos n).trans_le (slotDiag_bounds hk j hi).1
  have hq := q_pos
  have hs := pow_le_pow_left₀ (by positivity) (h j hi) 2
  calc
    _ = (slotDiag f g j / qR * ‖e j‖) ^ 2 * (qR ^ 2 / slotDiag f g j * ‖x j‖ ^ 2) := by
      rw [norm_mul]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (by positivity)

structure Estimate (words : List ℤ) (f g F G : Poly n) : Prop where
  weighted : ∀ j < n / 2, slotDiag f g j / qR * ‖error f g F G words j‖ ≤ R n
  unweighted : ∀ j < n / 2, ‖error f g F G words j‖ ≤ uTop (halfN n) * R n
  strict : uTop (halfN n) * R n < paper n
  signed : ∀ j < n / 2,
    Real.sqrt (slotDiag f g j) * ‖stored n words j‖ < 127 * n + 1 ∧
    ‖stored n words j‖ < (if n = 512 then 7600 else 21400 : ℝ) ∧
    ‖stored n words j‖ < 2 ^ 15
  euclidean : ∀ x : ℕ → ℂ,
    (∑ j ∈ Finset.range (n / 2), slotDiag f g j * ‖x j * error f g F G words j‖ ^ 2) ≤
      R n ^ 2 * ∑ j ∈ Finset.range (n / 2), qR ^ 2 / slotDiag f g j * ‖x j‖ ^ 2
  level_sum : R n + B n < (if n = 512 then 83293 else 265717 : ℝ) * Spectrum.u

/-- The same R applies to the diagonal-weighted traversal and to the
Q16.64 range test for the stored complex multiplier. -/
theorem signed_from_weighted (hk : KeyCond n f g F G) (i : ℕ) (hi : i < n / 2)
    {words : List ℤ}
    (hw : slotDiag f g i / qR * ‖error f g F G words i‖ ≤ R n) :
    Real.sqrt (slotDiag f g i) * ‖stored n words i‖ < 127 * n + 1 ∧
    ‖stored n words i‖ < (if n = 512 then 7600 else 21400 : ℝ) ∧
    ‖stored n words i‖ < 2 ^ 15 :=
  signed_from_error hk i hi _ (unweighted hk i hi (norm_nonneg _) hw) (UR_scaled hk.deg)

theorem estimate (T : Spec.Spectrum.Table126) (ht : Cert.Twiddle.TwiddleClose T)
    (hk : KeyCond n f g F G) : Estimate (keySpectrum T f g F G).roots f g F G := by
  have h := spectrum_weighted T ht hk
  refine ⟨h, fun i hi => unweighted hk i hi (norm_nonneg _) (h i hi), UR_bound hk.deg,
    fun i hi => signed_from_weighted hk i hi (words := (keySpectrum T f g F G).roots) (h i hi), ?_, budget hk.deg⟩
  exact fun x => operator hk _ x h

end Root

variable {xof : Expand.Xof} {tabs : Expand.Tables} {P : ℕ → ℤ} {S : Walk.Tables}
  {raw : List ℕ} {t : Storage.ExpandedKey} {κ : ℕ → ℝ}

theorem Admission.root_estimate (ha : Admission xof tabs κ raw f g F G t)
    (hx : Theorem1.SeedBytes xof) (hc : CertifiedTables tabs P S)
    (he : Encoded n raw f g F) (hu : UnitModQ f) (hk : KeyCond n f g F G) :
    Root.Estimate t.roots f g F G := by
  have hm := Math.Gram.matching_publicKey f g ((unit_iff_slots he.deg f).mp hu)
  obtain ⟨_, _, hf, hg⟩ := Theorem1.t1_encoded_facts xof hx he
  have hp := ha.prepared
  rw [Theorem1.t1_prepare_eq _ _ _ he, Theorem1.t1_expand_eq tabs hc.twiddle hc.selfadj
    hc.phase_bounded true f g F G _ hm hk hf hg] at hp
  rw [← Option.some.inj hp]
  exact Root.estimate tabs.twiddle hc.twiddle hk

end FalconQ64.Math.FullExpansion
