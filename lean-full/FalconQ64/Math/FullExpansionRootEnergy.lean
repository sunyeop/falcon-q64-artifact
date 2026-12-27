/-
Appendix A.3. The Euclidean norms of the exact cross spectrum and the
scaled quotient are both bounded by M. This gives the paper's error E
for the cross transform, with its first rotation exact on the grid.
-/
import FalconQ64.Math.FullExpansionRoot

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Root

open FalconQ64.Spec FalconQ64.Spec.KeyDomain
open FalconQ64.Math.Spectrum
open FalconQ64.Spec.Spectrum (Table126 fftDepth)
open FalconQ64.Cert.Twiddle (TwiddleClose)

noncomputable section

variable {n : ℕ} {f g F G : Poly n}

def M (n : ℕ) : ℝ := 127 * n * Real.sqrt (aMax n)
def E (n : ℕ) : ℝ := tErr (stages n) * M n + Real.sqrt (halfN n) * fTwo (stages n)

theorem M_nonneg (n : ℕ) : 0 ≤ M n := by unfold M; positivity
theorem E_nonneg (n : ℕ) : 0 ≤ E n := by
  exact add_nonneg (mul_nonneg (tErr_nonneg _) (M_nonneg n))
    (mul_nonneg (Real.sqrt_nonneg _) (fTwo_nonneg _))

theorem positive (n : ℕ) : 0 < aMax n := mul_pos (by norm_num [qR]) (uTop_pos _)

theorem M_sq (n : ℕ) : M n ^ 2 = aMax n * (127 * n) ^ 2 := by
  rw [M, mul_pow, Real.sq_sqrt (positive n).le, mul_comm]

private theorem small {P : Poly n} (h : ∀ i, |P i| ≤ 127) :
    (sqNorm P : ℝ) ≤ n * 127 ^ 2 := by
  have hu : (sqNorm P : ℤ) ≤ ∑ _ : Fin n, (127 : ℤ) ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i) _
  simpa using (show (sqNorm P : ℝ) ≤ ∑ _ : Fin n, (127 : ℝ) ^ 2 by exact_mod_cast hu)

theorem long_sum (hk : KeyCond n f g F G) :
    (∑ j ∈ Finset.range (n / 2), slotDiag F G j) ≤ (127 * n) ^ 2 := by
  have h := slotDiag_sum hk.deg F G id
  simp only [id] at h
  rw [h, KeyCondition.diag_sum (KeyCondition.keyCond_n_pos hk)
    (KeyCondition.deg_two_dvd hk.deg)]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (small hk.F_small) (small hk.G_small))
    (by positivity : 0 ≤ ((n / 2 : ℕ) : ℝ))) ?_
  rcases hk.deg with h | h <;> rw [h] <;> norm_num

theorem parseval (hn : n = 512 ∨ n = 1024) (p : Poly n) :
    (∑ j ∈ Finset.range (n / 2), ‖eval p (slotRoot n j)‖ ^ 2) =
      ((n / 2 : ℕ) : ℝ) * (sqNorm p : ℝ) := by
  have h := slotDiag_sum hn p p id
  simp only [id] at h
  rw [KeyCondition.diag_sum (by omega) (KeyCondition.deg_two_dvd hn)] at h
  simp only [slotDiag, Complex.normSq_eq_norm_sq, Finset.sum_add_distrib] at h
  linarith only [h]

theorem pair (hk : KeyCond n f g F G) (j : ℕ) (hj : j < n / 2) :
    ‖slotB f g F G j‖ ^ 2 ≤ aMax n * slotDiag F G j ∧
    (qR * ‖slotMult f g (crossPoly f g F G) j‖) ^ 2 ≤ aMax n * slotDiag F G j := by
  obtain ⟨hl, hr⟩ := slotDiag_bounds hk j hj
  have ha := (aMin_pos n).trans_le hl
  have hb : ‖slotB f g F G j‖ ^ 2 ≤ slotDiag f g j * slotDiag F G j :=
    cross_norm_sq_le hk j hj
  have h0 := slotDiag_nonneg F G j
  refine ⟨hb.trans (mul_le_mul_of_nonneg_right hr h0), ?_⟩
  have hq : qR ^ 2 ≤ aMax n * slotDiag f g j := by
    have he : qR ^ 2 = aMax n * aMin n := by
      have hu := uTop_pos (halfN n)
      unfold aMax aMin
      field_simp
    exact he.le.trans (mul_le_mul_of_nonneg_left hl (positive n).le)
  change (qR * ‖slotB f g F G j / (slotDiag f g j : ℂ)‖) ^ 2 ≤ _
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, mul_pow, div_pow,
    ← mul_div_assoc, div_le_iff₀ (by positivity)]
  calc
    _ ≤ (aMax n * slotDiag f g j) * (slotDiag f g j * slotDiag F G j) :=
      mul_le_mul hq hb (sq_nonneg _) (by have := positive n; positivity)
    _ = _ := by ring

theorem energy (hk : KeyCond n f g F G) :
    Real.sqrt (∑ j ∈ Finset.range (n / 2), ‖slotB f g F G j‖ ^ 2) ≤ M n ∧
    Real.sqrt (∑ j ∈ Finset.range (n / 2),
      (qR * ‖slotMult f g (crossPoly f g F G) j‖) ^ 2) ≤ M n := by
  have h : (∑ j ∈ Finset.range (n / 2), aMax n * slotDiag F G j) ≤ M n ^ 2 := by
    rw [← Finset.mul_sum, M_sq]
    exact mul_le_mul_of_nonneg_left (long_sum hk) (positive n).le
  constructor
  · exact sqrt_le_wit (M_nonneg n) ((Finset.sum_le_sum (fun i hi =>
      (pair hk i (Finset.mem_range.mp hi)).1)).trans h)
  · exact sqrt_le_wit (M_nonneg n) ((Finset.sum_le_sum (fun i hi =>
      (pair hk i (Finset.mem_range.mp hi)).2)).trans h)

theorem transform (T : Table126) (ht : TwiddleClose T) (hk : KeyCond n f g F G) :
    Real.sqrt (∑ j ∈ Finset.range (n / 2),
      ‖cHat T f g F G j - slotB f g F G j‖ ^ 2) ≤ E n := by
  obtain ⟨hst, hL, hd⟩ := stages_eq n hk.deg
  have hn : 2 * (n / 2) = n := by have := hk.deg; omega
  have hp : ∀ i, |extend (crossPoly f g F G) i| < 2 ^ 63 := by
    intro i
    unfold extend
    split_ifs with hi
    · have := KeyCondition.cross_coeff_abs_le hk ⟨i, hi⟩
      linarith
    · simp
  have he := (fft_q64_error T ht (fftDepth n) hd (extend (crossPoly f g F G)) hp 0 1).2.2
  rw [hL] at he
  simp only [hn, lanePoly_extend, zero_add, mul_one, sq_extend] at he
  have hM := (energy hk).1
  unfold slotB at hM
  rw [parseval hk.deg] at hM
  unfold E halfN
  rw [hst]
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_left hM (tErr_nonneg _)) (le_refl _))

theorem entry {a : ℕ → ℝ} {j k : ℕ} {b : ℝ} (hj : j < k)
    (h : Real.sqrt (∑ i ∈ Finset.range k, a i ^ 2) ≤ b) : a j ≤ b := by
  apply le_trans _ h
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum
    (f := fun i => a i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_range.mpr hj))

/-- The last scalar inequality in Appendix A.3, before rounding the
two bounds to 7600 and 21400. -/
theorem magnitude_limit (hn : n = 512 ∨ n = 1024) :
    (127 * n + 1) * Real.sqrt (uTop (halfN n) / qR) <
      (if n = 512 then 7600 else 21400 : ℝ) := by
  rw [show uTop (halfN n) / qR = (aMin n)⁻¹ by rw [aMin, inv_div],
    Real.sqrt_inv, ← div_eq_mul_inv, div_lt_iff₀ (Real.sqrt_pos.mpr (aMin_pos n))]
  rcases hn with rfl | rfl
  · norm_num
    linarith only [n512_SA]
  · norm_num
    linarith only [n1024_SA]

/-- Keep the error allowance ε explicit so the application can use
ε = U R from the weighted estimate for this same multiplier. -/
theorem magnitude_from_error (hk : KeyCond n f g F G) (j : ℕ) (hj : j < n / 2)
    (r : ℂ) {ε : ℝ} (hr : ‖r - slotMult f g (crossPoly f g F G) j‖ ≤ ε)
    (hs : Real.sqrt (aMax n) * ε < 1) :
    Real.sqrt (slotDiag f g j) * ‖r‖ ≤ 127 * n + Real.sqrt (aMax n) * ε ∧
    Real.sqrt (slotDiag f g j) * ‖r‖ < 127 * n + 1 ∧
    ‖r‖ < (127 * n + 1) * Real.sqrt (uTop (halfN n) / qR) := by
  have hl : slotDiag F G j ≤ (127 * n) ^ 2 :=
    (Finset.single_le_sum (f := slotDiag F G) (fun i _ => slotDiag_nonneg F G i)
      (Finset.mem_range.mpr hj)).trans (long_sum hk)
  obtain ⟨hmin, hmax⟩ := slotDiag_bounds hk j hj
  have ha := (aMin_pos n).trans_le hmin
  let b := slotMult f g (crossPoly f g F G) j
  have hb : Real.sqrt (slotDiag f g j) * ‖b‖ ≤ 127 * n := by
    have hs := Real.sqrt_pos.mpr ha
    have hbs := (slotB_bounds hk j hj).1.trans hl
    have hs2 := Real.sq_sqrt ha.le
    change Real.sqrt (slotDiag f g j) * ‖slotB f g F G j / (slotDiag f g j : ℂ)‖ ≤ _
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    have heq : Real.sqrt (slotDiag f g j) * (‖slotB f g F G j‖ / slotDiag f g j) =
        ‖slotB f g F G j‖ / Real.sqrt (slotDiag f g j) := by
      field_simp
      rw [hs2, mul_comm]
    rw [heq]
    exact le_of_sq_le_sq hbs (by positivity)
  have he : Real.sqrt (slotDiag f g j) * ‖r - b‖ ≤ Real.sqrt (aMax n) * ε :=
    mul_le_mul (Real.sqrt_le_sqrt hmax) hr (norm_nonneg _) (Real.sqrt_nonneg _)
  have hm : Real.sqrt (slotDiag f g j) * ‖r‖ ≤ 127 * n + Real.sqrt (aMax n) * ε := by
    have h := mul_le_mul_of_nonneg_left (norm_sub_norm_le r b)
      (Real.sqrt_nonneg (slotDiag f g j))
    linarith only [h, hb, he]
  have ht : Real.sqrt (slotDiag f g j) * ‖r‖ < 127 * n + 1 := by linarith only [hm, hs]
  refine ⟨hm, ht, ?_⟩
  rw [show uTop (halfN n) / qR = (aMin n)⁻¹ by rw [aMin, inv_div],
    Real.sqrt_inv, ← div_eq_mul_inv, lt_div_iff₀ (Real.sqrt_pos.mpr (aMin_pos n)), mul_comm]
  exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmin) (norm_nonneg r)).trans_lt ht

theorem signed_from_error (hk : KeyCond n f g F G) (j : ℕ) (hj : j < n / 2)
    (r : ℂ) {ε : ℝ} (hr : ‖r - slotMult f g (crossPoly f g F G) j‖ ≤ ε)
    (hs : Real.sqrt (aMax n) * ε < 1) :
    Real.sqrt (slotDiag f g j) * ‖r‖ < 127 * n + 1 ∧
    ‖r‖ < (if n = 512 then 7600 else 21400 : ℝ) ∧ ‖r‖ < 2 ^ 15 := by
  obtain ⟨_, ha, hb⟩ := magnitude_from_error hk j hj r hr hs
  have ht := hb.trans (magnitude_limit hk.deg)
  exact ⟨ha, ht, ht.trans (by split <;> norm_num)⟩

/-- The independent per-slot certificate also implies the signed range. -/
theorem magnitude (hk : KeyCond n f g F G) (j : ℕ) (hj : j < n / 2) (r : ℂ)
    (hr : ‖r - slotMult f g (crossPoly f g F G) j‖ < cap n) :
    Real.sqrt (slotDiag f g j) * ‖r‖ < 127 * n + 1 ∧
    ‖r‖ < (if n = 512 then 7600 else 21400 : ℝ) ∧ ‖r‖ < 2 ^ 15 :=
  signed_from_error hk j hj r hr.le (scaled hk.deg)

end
end FalconQ64.Math.FullExpansion.Root
