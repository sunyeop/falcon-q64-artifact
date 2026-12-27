/-
Appendix A.7. A trace accepted at either Q32.32 threshold implies the
corresponding strict upper bound on T. Witnesses for the square roots
are integral dyadics, checked by rational arithmetic in the kernel.
-/
import FalconQ64.Math.FullExpansionTrace

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Q32
noncomputable section

open FalconQ64.Spec.KeyDomain

variable {n : ℕ} {f g F G : Poly n}

def fndsaCut : ℕ := 72107278641426
def ntrugenCut : ℕ := 72251709809335

def P (s : ℝ) : ℝ := (s + 552 * u) / (1 - 10 * u) + a

/-- 1449/64 is an upper bound on √512. -/
def cMax : ℝ := E * (1449 / 64) / 12289

theorem c_bound {m : ℕ} (hm : m ≤ 512) : 0 ≤ c m ∧ c m ≤ cMax := by
  have he := E_pos
  have hm' : Real.sqrt m ≤ 1449 / 64 := by
    apply (Real.sqrt_le_left (by norm_num)).mpr
    exact le_trans (show (m : ℝ) ≤ 512 by exact_mod_cast hm) (by norm_num)
  exact ⟨by unfold c; positivity,
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm' he.le) (by norm_num)⟩

namespace Trace

variable (t : Trace f g) (h : Initial f g F G)

include h in
theorem after_cutoff {cut : ℕ} {s : ℝ} (hcut : t.Accepts cut) (hs : 0 ≤ s)
    (hs2 : (cut + 2048 : ℝ) * u ≤ s ^ 2) :
    length (t.Y 0) / Real.sqrt (n / 2 : ℕ) + a ≤ P s := by
  have hm : ((n / 2 : ℕ) : ℝ) ≤ 512 := by
    exact_mod_cast (show n / 2 ≤ 512 by have := h.deg; omega)
  have hs' : length (t.Y t.stages) ≤ s := by
    unfold Accepts at hcut
    rw [← sq_le_sq₀ (length_nonneg _) hs]
    linarith [t.floor_sum.1, mul_le_mul_of_nonneg_right hm u_pos.le]
  apply add_le_add _ le_rfl
  rw [le_div_iff₀ (by norm_num [u])]
  linarith [(t.measured_bounds h).1]

include h in
theorem cutoff_bound {cut : ℕ} {s T : ℝ}
    (hcut : t.Accepts cut) (hs : 0 ≤ s) (hs2 : (cut + 2048 : ℝ) * u ≤ s ^ 2)
    (hc : cMax * P s < 1 / 2 ^ 18) (hT : (P s / (1 - cMax * P s)) ^ 2 < T) :
    Tmean n f g < T := by
  have hm : n / 2 ≤ 512 := by have := h.deg; omega
  obtain ⟨hc0, hc'⟩ := c_bound hm
  have hP : 0 ≤ P s := by
    unfold P a
    have hu := u_pos
    have he := E_pos
    have hv : 0 ≤ 1 - 10 * u := by norm_num [u]
    positivity
  have hH := Real.sqrt_nonneg (Tmean n f g)
  have h1 := (t.ideal_length h).1.trans
    (mul_le_mul_of_nonneg_left (t.after_cutoff h hcut hs hs2) (by positivity))
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hH) hP
  have hd : 0 < 1 - cMax * P s := by linarith
  have h3 : Real.sqrt (Tmean n f g) ≤ P s / (1 - cMax * P s) := by
    rw [le_div_iff₀ hd]
    linarith
  rw [← h.dual_sq]
  exact lt_of_le_of_lt (pow_le_pow_left₀ hH h3 2) hT

include h in
theorem fndsa (hcut : t.Accepts fndsaCut) : Tmean n f g < 16789 := by
  apply t.cutoff_bound h (s := 1086924861 / 2 ^ 23) hcut
  all_goals norm_num [fndsaCut, cMax, P, a, E, u]

include h in
theorem ntrugen (hcut : t.Accepts ntrugenCut) : Tmean n f g < 16822584 / 1000 := by
  apply t.cutoff_bound h (s := 544006437 / 2 ^ 22) hcut
  all_goals norm_num [ntrugenCut, cMax, P, a, E, u]

include h in
theorem keyCond (hcut : t.Accepts fndsaCut ∨ t.Accepts ntrugenCut) : KeyCond n f g F G := by
  refine ⟨h.deg, h.ntru, h.boundF, h.boundG, h.norm_le, ?_⟩
  norm_num [Tstar]
  rcases hcut with hh | hh
  · linarith [t.fndsa h hh]
  · linarith [t.ntrugen h hh]

include h in
/-- The cutoff is not used to show these pre-test range bounds. -/
theorem safe_forward :
    length (t.X t.stages) < 2991 ∧
    ∀ j, 1 / 253 < t.D j ∧ t.D j < 8940101 ∧ 1 / t.D j < 253 := by
  have hm : n / 2 ≤ 512 := by have := h.deg; omega
  have hh : length (t.X t.stages) < 2990 + (1 / 2 ^ 16 : ℝ) + 1 / 2 ^ 16 := by
    have h' := t.forward_length h
    unfold E at h'
    linarith [sqrt_m_le hm]
  refine ⟨by linarith, fun j => ?_⟩
  have hd := h.denominator_lower t.fourier (t.error h) t.denom j
  have hd' : 0 < t.D j := by linarith
  refine ⟨hd, ?_, ?_⟩
  · apply lt_of_le_of_lt (t.denom.error j).2
    apply lt_of_le_of_lt (pow_le_pow_left₀ (radius_nonneg _ _) ((radius_le _ _).trans hh.le) 2)
    norm_num
  · rw [div_lt_iff₀ hd']
    linarith

include h in
theorem safe_products (j : Fin (n / 2)) : radius (t.Y 0) j < 196000 := by
  have hh := h.upper t.fourier (t.error h) t.denom j
  have hx := h.slot_lower t.fourier j
  have h0 : 12289 / radius (t.x t.stages) j < 12289 * 11 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hm : n / 2 ≤ 512 := by have := h.deg; omega
  have ha : 0 ≤ a := by norm_num [a, E, u]
  have hr := (t.dual.error (sqrt_bound h) (t.forward_length h)).trans
    (mul_le_mul_of_nonneg_right (sqrt_m_le hm) ha)
  have hs := (abs_le.mp ((min_radius _ _ j).trans hr)).2
  have hh' : 23 * a < 1 := by norm_num [a, E, u]
  linarith

include h in
theorem final_squares : length (t.Y t.stages) ^ 2 < 33049000 := by
  have hn : (n : ℝ) ≤ 1024 := by exact_mod_cast (show n ≤ 1024 by have := h.deg; omega)
  have hH : Real.sqrt (Tmean n f g) ≤ 574737 / 100 := by
    apply (Real.sqrt_le_left (by norm_num)).mpr
    linarith [h.dual_bound]
  have hu := u_pos
  have hb := (t.ideal_length h).2
  have h0 : length (t.Y 0) / Real.sqrt (n / 2 : ℕ) ≤ 4097 / 4096 * (574737 / 100) + a :=
    hb.trans (by linarith)
  have h1 := (t.measured_bounds h).2.trans
    (add_le_add (mul_le_mul_of_nonneg_left h0 (by positivity)) le_rfl)
  apply lt_of_le_of_lt (pow_le_pow_left₀ (length_nonneg _) h1 2)
  norm_num [a, E, u]

include h in
theorem safe_final : ∑ p, t.S p < 33049000 :=
  lt_of_le_of_lt t.floor_sum.2 (t.final_squares h)

end Trace

/-- Corollary 1 for the Q32.32 norm tests, including the lift of the
modular check. Input encodability is stated explicitly. -/
theorem keyCond_of_test {raw : List ℕ} (hE : Encoded n raw f g F)
    (hF : ∀ i, |F i| ≤ 127) (hG : ∀ i, |G i| ≤ 127)
    (hd : GeneratorDetCheck f g F G) (hs : sqNorm f + sqNorm g ≤ 16822)
    (t : Trace f g) (hcut : t.Accepts fndsaCut ∨ t.Accepts ntrugenCut) :
    KeyCond n f g F G :=
  t.keyCond ⟨hE.deg, generator_det_exact hE hF hG hd, hF, hG, hs⟩ hcut

end
end FalconQ64.Math.FullExpansion.Q32
