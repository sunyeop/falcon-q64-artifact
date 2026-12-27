/-
Range checks in Appendix A.7. The cutoff test is not used: these bounds
hold before deciding whether or not to keep the candidate key.
-/
import FalconQ64.Math.FullExpansionGenerator

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Q32
noncomputable section

open FalconQ64.Spec.KeyDomain

variable {m n : ℕ} {f g F G : Poly n}

theorem coord_le (x : Vec m) (p : Fin m × Bool) : ‖x p‖ ≤ length x := by
  rw [← sq_le_sq₀ (norm_nonneg _) (length_nonneg _), length_sq]
  exact Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ p)

namespace Trace

variable (t : Trace f g) (h : Initial f g F G)

include h in
theorem forward_prefix (i : ℕ) (hi : i ≤ t.stages) : length (t.X i) < 2991 := by
  have hm : n / 2 ≤ 512 := by have := h.deg; omega
  have hk := t.stage_bound h
  have h0 := forward_gain t.forward.step
  have h1 : (2 : ℝ) ^ t.stages = (n / 2 : ℕ) := by exact_mod_cast t.count
  rw [h1, t.fourier.length_eq] at h0
  have h2 : length (t.x 0) ≤ 130 := by
    apply (mul_le_mul_iff_right₀ (lt_of_lt_of_le (by norm_num) (sqrt_bound h))).mp
    rw [← h0]
    exact h.firstNorm
  have hs := fun j (hj : j < i) => t.forward.step j (lt_of_lt_of_le hj hi)
  have hr := forward_error hm (hi.trans hk) h2 t.forward.1 hs
  have hx : Real.sqrt ((2 : ℝ) ^ i) ≤ 23 := by
    apply le_trans _ (sqrt_m_le hm)
    rw [← h1]
    exact Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) hi)
  have hg := forward_gain hs
  have h3 := mul_le_mul hx h2 (length_nonneg _) (by norm_num)
  unfold E at hr
  linarith [length_sub (t.X i) (t.x i)]

include h in
theorem reciprocal_range {j : Fin (n / 2)} {R : ℝ} (hr : |R - 1 / t.D j| ≤ u / 2) :
    0 < R ∧ R < 253 := by
  have hx := h.represented_lower t.fourier (t.error h) j
  have h0 := pow_le_pow_left₀ (show 0 ≤ 1 / 11 - E by norm_num [E]) hx 2
  have h1 := (t.denom.error j).1
  have h2 : 1 / 128 < t.D j := by
    linarith [show 1 / 128 < (1 / 11 - E) ^ 2 - 4 * u by norm_num [u, E]]
  have hd : 0 < t.D j := by linarith
  have h3 : 1 / t.D j < 128 := by rw [div_lt_iff₀ hd]; linarith
  have h4 : 1 / 8940101 ≤ 1 / t.D j :=
    one_div_le_one_div_of_le hd ((t.safe_forward h).2 j).2.1.le
  rw [abs_le] at hr
  unfold u at hr
  constructor <;> linarith

include h in
theorem dual_product {j : Fin (n / 2)} {R : ℝ} (hr : |R - 1 / t.D j| ≤ u / 2) :
    12289 * |R| * radius (t.X t.stages) j < 196000 := by
  have hR := (t.reciprocal_range h hr).1
  have h1 := h.upper t.fourier (t.error h) t.denom j
  rw [h.dual_radius t.fourier (t.error h) t.denom j] at h1
  have hf := h.slot_lower t.fourier j
  have h2 : 12289 / radius (t.x t.stages) j < 12289 * 11 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hu := u_pos
  have h3 := mul_le_mul_of_nonneg_right (abs_le.mp hr).2
    (radius_nonneg (t.X t.stages) j)
  have h4 := mul_le_mul_of_nonneg_left
    ((radius_le _ j).trans (t.safe_forward h).1.le) hu.le
  rw [abs_of_pos hR]
  rw [div_eq_mul_inv 12289 (t.D j)] at h1
  rw [one_div] at h3
  linarith [show 12289 * u * 2991 < 1 by norm_num [u]]

include h in
theorem dual_length : length (t.Y 0) ≤ 132250 := by
  have hn : (n : ℝ) ≤ 1024 := by exact_mod_cast (show n ≤ 1024 by have := h.deg; omega)
  have hH : Real.sqrt (Tmean n f g) ≤ 574737 / 100 := by
    apply (Real.sqrt_le_left (by norm_num)).mpr
    linarith [h.dual_bound]
  have hm : n / 2 ≤ 512 := by have := h.deg; omega
  have hp : 0 < Real.sqrt (n / 2 : ℕ) := lt_of_lt_of_le (by norm_num) (sqrt_bound h)
  have h1 : length (t.Y 0) / Real.sqrt (n / 2 : ℕ) ≤ 5750 := by
    linarith [(t.ideal_length h).2, show a < 1 by norm_num [a, E, u]]
  rw [div_le_iff₀ hp] at h1
  linarith [sqrt_m_le hm]

include h in
theorem inverse_prefix (i : ℕ) (hi : i ≤ t.stages) :
    length (t.Y i) < 132251 := by
  have hm : n / 2 ≤ 512 := by have := h.deg; omega
  have hk := hi.trans (t.stage_bound h)
  have hs := fun j (hj : j < i) => t.inverse.step j (lt_of_lt_of_le hj hi)
  have h1 : 1 ≤ Real.sqrt ((2 : ℝ) ^ i) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    simpa using one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := i)
  have h2 : length (t.Y 0) / Real.sqrt ((2 : ℝ) ^ i) ≤ 132250 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [t.dual_length h]
  have h3 := (inverse_relative_lt hk).le
  have hu := u_pos
  have h4 := div_nonneg (length_nonneg (t.Y 0)) (Real.sqrt_nonneg ((2:ℝ)^i))
  refine (inverse_geometric hm hs).2.le.trans_lt ?_
  refine (add_le_add (mul_le_mul (add_le_add le_rfl h3) h2 h4
    (show 0 ≤ 1 + 10 * u by positivity)) le_rfl).trans_lt ?_
  norm_num [u]

include h in
theorem partial_sum (I : Finset (Fin (n / 2) × Bool)) :
    ∑ p ∈ I, t.S p < 33049000 := by
  apply lt_of_le_of_lt _ (t.final_squares h)
  rw [length_sq]
  exact (Finset.sum_le_sum (s := I) (fun p _ => (t.sum p).error.2)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun _ _ _ => sq_nonneg _))

end Trace

end
end FalconQ64.Math.FullExpansion.Q32
