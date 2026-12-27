/-
The complex error of the root multipliers
in Appendix A.3. Use the energy estimate of the cross transform for a
single slot. The rounding term can use an unweighted estimate for the
quotient, since the desired absolute bound has no factor a_j / q.
-/
import FalconQ64.Math.FullExpansionLeaf

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion

open FalconQ64.Spec FalconQ64.Spec.KeyDomain
open FalconQ64.Math.Spectrum
open FalconQ64.Spec.Spectrum (Table126)
open FalconQ64.Cert.Twiddle (TwiddleClose)

variable {n : ℕ} {f g F G : Poly n}

namespace Root

noncomputable def stored (n : ℕ) (words : List ℤ) (j : ℕ) : ℂ :=
  ⟨(words.getD j 0 : ℝ) / 2 ^ 64, (words.getD (n / 2 + j) 0 : ℝ) / 2 ^ 64⟩

noncomputable def cap (n : ℕ) : ℝ := if n = 512 then 11 / 2 ^ 44 else 9 / 2 ^ 41

noncomputable def paper (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (- (if n = 512 then 4030 else 3755 : ℝ) / 100)

theorem cap_le (hn : n = 512 ∨ n = 1024) : cap n ≤ paper n := by
  rcases hn with rfl | rfl
  · have h := Cert.ExpPoly.le_two_rpow_of_nat 11 (2 ^ 44) 4030 (by norm_num) (by decide +kernel)
    norm_num [cap, paper] at h ⊢
    exact h
  · have h := Cert.ExpPoly.le_two_rpow_of_nat 9 (2 ^ 41) 3755 (by norm_num) (by decide +kernel)
    norm_num [cap, paper] at h ⊢
    exact h

theorem scaled (hn : n = 512 ∨ n = 1024) : Real.sqrt (aMax n) * cap n < 1 := by
  have hs : Real.sqrt (aMax n) ≤ 2 ^ 12 := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · norm_num
    rcases hn with rfl | rfl
    · exact n512_aMax.trans (by norm_num)
    · exact n1024_aMax.trans (by norm_num)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs (by unfold cap; split <;> norm_num)) ?_
  unfold cap
  split <;> norm_num

/-- The norm of the error in a single complex output is bounded by the
Euclidean norm of all the errors. No independence assumption is used. -/
theorem cross (T : Table126) (ht : TwiddleClose T) (hk : KeyCond n f g F G)
    (j : ℕ) (hj : j < n / 2) :
    ‖cHat T f g F G j - slotB f g F G j‖ ≤ EBTwo n := by
  apply le_trans _ (cross_error T ht hk).2
  apply Real.le_sqrt_of_sq_le
  exact Finset.single_le_sum
    (f := fun i => ‖cHat T f g F G i - slotB f g F G i‖ ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_range.mpr hj)

private theorem round {n : ℕ} {δ E m A : ℝ} {r Q b : ℂ}
    (hE : ‖Q - b‖ * δ ≤ E + dAMax n * m) (hm : ‖b‖ ≤ m)
    (hA : 0 < A) (hδ : A ≤ δ)
    (hr : ‖r - Q‖ ≤ 5 * Spectrum.u * ‖Q‖ + Real.sqrt 2 * (3 * Spectrum.u)) :
    ‖r - b‖ ≤ (E + dAMax n * m) / A +
      5 * Spectrum.u * (m + (E + dAMax n * m) / A) + 6 * Spectrum.u := by
  have hq : ‖Q - b‖ ≤ (E + dAMax n * m) / A :=
    (le_div_iff₀ hA).mpr ((mul_le_mul_of_nonneg_left hδ (norm_nonneg _)).trans hE)
  have hQ : ‖Q‖ ≤ m + (E + dAMax n * m) / A := by
    linarith [norm_sub_norm_le Q b]
  have hs : Real.sqrt 2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
  have hu : 0 < Spectrum.u := by norm_num [Spectrum.u]
  linarith only [norm_sub_le_norm_sub_add_norm_sub r Q b, hr, hq, mul_le_mul_of_nonneg_left hQ
    (by positivity : 0 ≤ 5 * Spectrum.u), mul_le_mul_of_nonneg_right hs
    (by positivity : 0 ≤ 3 * Spectrum.u)]

theorem absolute (T : Table126) (ht : TwiddleClose T) (hk : KeyCond n f g F G)
    (D : ℕ → ℤ) (hd : DiagClose f g D) (j : ℕ) (hj : j < n / 2) :
    ‖stored n (keySpectrumD T D f g F G).roots j - slotMult f g (crossPoly f g F G) j‖ < cap n := by
  let Q := cHat T f g F G j / (aHatD D j : ℂ)
  let b := slotMult f g (crossPoly f g F G) j
  let r := rootHatD T D (f := f) (g := g) (F := F) (G := G) j
  have hw : stored n (keySpectrumD T D f g F G).roots j = r := by
    obtain ⟨_, hre, him⟩ := keySpectrumD_parts T D f g F G j hj
    rw [stored, hre, him]
    rfl
  rw [hw]
  have hdg := (slotDiag_bounds hk j hj).1
  have ha := (aMin_pos n).trans_le hdg
  have ha' : aMin n - dAMax n ≤ aHatD D j := by
    unfold aHatD
    linarith only [hdg, (abs_le.mp (hd j hj)).1]
  have hm := (slotB_bounds hk j hj).2.2
  have hb : ‖b‖ ≤ Real.sqrt (cStar n / aMin n) := by
    change ‖slotB f g F G j / (slotDiag f g j : ℂ)‖ ≤ _
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    exact hm
  obtain ⟨r1, r2⟩ := slot_round_gen T hk D hd j hj
  have hu : 0 < Spectrum.u := by norm_num [Spectrum.u]
  have hr := norm_newton r Q (5 * Spectrum.u) (3 * Spectrum.u)
    (by positivity) (by positivity) r1 r2
  have hq := slot_quot_close T hk D hd j hj
  have hb' : ∀ m E : ℝ, Real.sqrt (cStar n / aMin n) ≤ m → EBTwo n ≤ E →
      ‖Q - b‖ * aHatD D j ≤ E + dAMax n * m :=
    fun _ _ hm' he => hq.trans (add_le_add ((cross T ht hk j hj).trans he)
      (mul_le_mul_of_nonneg_left (hm.trans hm') (dAMax_nonneg n)))
  rcases hk.deg with h | h <;> subst n
  · have hm' := n512_SCA.trans (show _ ≤ (7000 : ℝ) by norm_num)
    have he := n512_EBTwo.trans (show _ ≤ (3 : ℝ) / 2 ^ 36 by norm_num)
    have hA : 74 ≤ aHatD D j := le_trans
      (by norm_num [dAMax, gainCap, Spectrum.u])
      ((sub_le_sub n512_A (le_refl (dAMax 512))).trans ha')
    refine lt_of_le_of_lt (round (hb' _ _ hm' he) (hb.trans hm') (by norm_num) hA hr) ?_
    norm_num [cap, Spectrum.u, dAMax, gainCap]
  · have hm' := n1024_SCA.trans (show _ ≤ (20000 : ℝ) by norm_num)
    have he := n1024_EBTwo.trans (show _ ≤ (9 : ℝ) / 2 ^ 36 by norm_num)
    have hA : 37 ≤ aHatD D j := le_trans
      (by norm_num [dAMax, gainCap, Spectrum.u])
      ((sub_le_sub n1024_A (le_refl (dAMax 1024))).trans ha')
    refine lt_of_le_of_lt (round (hb' _ _ hm' he) (hb.trans hm') (by norm_num) hA hr) ?_
    norm_num [cap, Spectrum.u, dAMax, gainCap]

theorem spectrum (T : Table126) (ht : TwiddleClose T) (hk : KeyCond n f g F G)
    (j : ℕ) (hj : j < n / 2) :
    ‖stored n (keySpectrum T f g F G).roots j - slotMult f g (crossPoly f g F G) j‖ < cap n :=
  absolute T ht hk _ (diagClose_gramWords _ SelfAdjoint.refConsts_close hk) j hj

end Root

variable {xof : Expand.Xof} {tabs : Expand.Tables} {P : ℕ → ℤ} {S : Walk.Tables}
  {raw : List ℕ} {t : Storage.ExpandedKey} {κ : ℕ → ℝ}

/-- Full Appendix A.3 for the pair of root words on the actual record. -/
theorem Admission.root_error (ha : Admission xof tabs κ raw f g F G t)
    (hx : Theorem1.SeedBytes xof) (hc : CertifiedTables tabs P S)
    (he : Encoded n raw f g F) (hu : UnitModQ f) (hk : KeyCond n f g F G)
    (j : ℕ) (hj : j < n / 2) :
    ‖Root.stored n t.roots j - slotMult f g (crossPoly f g F G) j‖ < Root.cap n ∧
    Root.cap n ≤ Root.paper n ∧ Real.sqrt (aMax n) * Root.cap n < 1 := by
  refine ⟨?_, Root.cap_le hk.deg, Root.scaled hk.deg⟩
  have hm := Math.Gram.matching_publicKey f g ((unit_iff_slots he.deg f).mp hu)
  obtain ⟨_, _, hf, hg⟩ := Theorem1.t1_encoded_facts xof hx he
  have hp := ha.prepared
  rw [Theorem1.t1_prepare_eq _ _ _ he, Theorem1.t1_expand_eq tabs hc.twiddle hc.selfadj
    hc.phase_bounded true f g F G _ hm hk hf hg] at hp
  rw [← Option.some.inj hp]
  exact Root.spectrum tabs.twiddle hc.twiddle hk j hj

end FalconQ64.Math.FullExpansion
