/-
Appendix A.7. The model is a list of permutations and local butterflies for
the two polynomials together. Neither a forward FFT error bound nor an
inverse transform gain bound is a hypothesis of the acceptance theorem.
-/
import FalconQ64.Math.FullExpansionSeries

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Q32
noncomputable section

variable {m : ℕ}

/-- One stage with the same indexing in the exact and computed transforms.
The 3u and 6u arithmetic contracts are discharged in FullExpansionRound. -/
def ForwardStep (x y X Y : Vec m) : Prop :=
  ∃ (ei eo : Perm m) (w t : Fin m → ℂ),
    (∀ j, ‖w j‖ = 1) ∧ (∀ j, ‖t j - w j‖ ≤ u) ∧
    y ∘ eo = forward w (x ∘ ei) ∧
    ∀ p, ‖Y (eo p) - forward t (X ∘ ei) p‖ ≤ 3 * u

def InverseStep (X Y : Vec m) : Prop :=
  ∃ (ei eo : Perm m) (w t : Fin m → ℂ),
    (∀ j, ‖w j‖ = 1) ∧ (∀ j, ‖t j - w j‖ ≤ u) ∧
    ∀ j, radius (Y ∘ eo - inverse t (X ∘ ei)) j ≤ 6 * u

theorem sqrt_m_le (hm : m ≤ 512) : Real.sqrt m ≤ 23 := by
  apply (Real.sqrt_le_left (by norm_num)).mpr
  exact le_trans (show (m : ℝ) ≤ 512 by exact_mod_cast hm) (by norm_num)

theorem length_coord (x : Vec m) (c : ℝ) (hc : 0 ≤ c) (h : ∀ p, ‖x p‖ ≤ c) :
    length x ≤ Real.sqrt (2 * m) * c := by
  rw [← sq_le_sq₀ (length_nonneg _) (by positivity), length_sq, mul_pow, Real.sq_sqrt (by positivity)]
  calc ∑ p, ‖x p‖ ^ 2 ≤ ∑ _ : Fin m × Bool, c ^ 2 :=
          Finset.sum_le_sum fun p _ => pow_le_pow_left₀ (norm_nonneg _) (h p) 2
    _ = _ := by simp [mul_comm]

theorem ForwardStep.gain {x y X Y : Vec m} (hs : ForwardStep x y X Y) :
    length y = Real.sqrt 2 * length x := by
  obtain ⟨ei, eo, w, t, hw, _, hy, _⟩ := hs
  rw [← length_perm y eo, hy, length_forward w hw, length_perm]

theorem ForwardStep.bound_dim {x y X Y : Vec m} (hs : ForwardStep x y X Y) :
    length (Y - y) ≤ Real.sqrt (2 * m) * (3 * u) + Real.sqrt 2 * u * length X +
      Real.sqrt 2 * length (X - x) := by
  obtain ⟨ei, eo, w, t, hw, ht, hy, hY⟩ := hs
  have hu := u_pos
  have h0 : length (Y ∘ eo - forward t (X ∘ ei)) ≤ Real.sqrt (2 * m) * (3 * u) :=
    length_coord _ (3 * u) (by positivity) hY
  have h1 := perturb_forward w t ht (X ∘ ei)
  rw [length_perm X ei] at h1
  rw [← length_perm (Y - y) eo]
  change length (Y ∘ eo - y ∘ eo) ≤ _
  rw [hy]
  refine (length_dist _ (forward w (X ∘ ei)) _).trans (add_le_add ?_ ?_)
  · exact (length_dist _ (forward t (X ∘ ei)) _).trans (add_le_add h0 h1)
  · rw [forward_sub, length_forward w hw]
    change Real.sqrt 2 * length ((X - x) ∘ ei) ≤ _
    rw [length_perm]

theorem ForwardStep.bound {x y X Y : Vec m} (hs : ForwardStep x y X Y) (hm : m ≤ 512) :
    length (Y - y) ≤ 96 * u + Real.sqrt 2 * u * length X +
      Real.sqrt 2 * length (X - x) := by
  have hu := u_pos
  have h : Real.sqrt (2 * m) ≤ 32 := by
    apply (Real.sqrt_le_left (by norm_num)).mpr
    linarith [show (m : ℝ) ≤ 512 by exact_mod_cast hm]
  linarith only [hs.bound_dim, mul_le_mul_of_nonneg_right h hu.le]

theorem InverseStep.bound {X Y : Vec m} (hs : InverseStep X Y) (hm : m ≤ 512) :
    (1 - u) / Real.sqrt 2 * length X - 138 * u ≤ length Y ∧
    length Y ≤ (1 + u) / Real.sqrt 2 * length X + 138 * u := by
  obtain ⟨ei, eo, w, t, hw, ht, hY⟩ := hs
  have hu := u_pos
  have h0 : length (Y ∘ eo - inverse t (X ∘ ei)) ≤ 138 * u := by
    apply (length_le_of_pair _ (6 * u) (by positivity) hY).trans
    nlinarith [mul_le_mul_of_nonneg_right (sqrt_m_le hm) hu.le]
  have h1 := perturb_inverse w t ht (X ∘ ei)
  have h2 := (length_dist _ _ _).trans (add_le_add h0 h1)
  rw [length_perm X ei] at h2
  have h3 := length_sub (Y ∘ eo) (inverse w (X ∘ ei))
  have h4 := length_sub (inverse w (X ∘ ei)) (Y ∘ eo)
  have heq : length (inverse w (X ∘ ei) - Y ∘ eo) = length (Y ∘ eo - inverse w (X ∘ ei)) := by
    simp only [length, Pi.sub_apply, norm_sub_rev (inverse _ _ _) ((Y ∘ eo) _)]
  rw [heq] at h4
  rw [length_perm Y eo, length_inverse w hw, length_perm] at h3 h4
  rw [sub_div, add_div, sub_mul, add_mul]
  constructor <;> linarith

/-- Normalized length of an exact transform after any prefix. -/
theorem forward_gain {k : ℕ} {x X : ℕ → Vec m}
    (hs : ∀ i < k, ForwardStep (x i) (x (i + 1)) (X i) (X (i + 1))) :
    length (x k) = Real.sqrt (2 ^ k) * length (x 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [(hs k (by omega)).gain, ih (fun i hi => hs i (by omega)), pow_succ',
      Real.sqrt_mul (by norm_num), mul_assoc]

private theorem sqrt_two : Real.sqrt 2 * (1 + u) ≤ 10 / 7 := by
  have h1 : Real.sqrt 2 ≤ 99 / 70 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  apply (mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 + u by norm_num [u])).trans
  norm_num [u]

private theorem budget_step {a e b d : ℝ} {k : ℕ} (ha : 0 ≤ a) (he : 0 ≤ e)
    (hg : b = Real.sqrt 2 * a)
    (hs : d ≤ 96 * u + Real.sqrt 2 * u * (e + a) + Real.sqrt 2 * e)
    (hA : a ≤ 130 * (10 / 7) ^ k) (hE : e ≤ k * 200 * u * (10 / 7) ^ k) :
    b ≤ 130 * (10 / 7) ^ (k + 1) ∧ d ≤ (k + 1 : ℕ) * 200 * u * (10 / 7) ^ (k + 1) := by
  have hu := u_pos
  have hh : Real.sqrt 2 ≤ 10 / 7 := by nlinarith [sqrt_two, Real.sqrt_nonneg 2]
  rw [pow_succ, Nat.cast_add, Nat.cast_one]
  constructor
  · rw [hg]
    exact (mul_le_mul hh hA ha (by norm_num)).trans_eq (by ring)
  · have h1 := mul_le_mul sqrt_two hE he (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul hh hA ha (by norm_num)) hu.le
    have h3 := mul_le_mul_of_nonneg_left
      (one_le_pow₀ (show (1 : ℝ) ≤ 10 / 7 by norm_num) (n := k)) hu.le
    linarith

theorem forward_budget {k : ℕ} {x X : ℕ → Vec m}
    (hm : m ≤ 512) (ha : length (x 0) ≤ 130) (h0 : X 0 = x 0)
    (hs : ∀ i < k, ForwardStep (x i) (x (i + 1)) (X i) (X (i + 1))) :
    length (x k) ≤ 130 * (10 / 7) ^ k ∧
    length (X k - x k) ≤ k * 200 * u * (10 / 7) ^ k := by
  induction k with
  | zero => simpa [h0, length] using ha
  | succ k ih =>
    obtain ⟨hA, hE⟩ := ih (fun i hi => hs i (by omega))
    have hx := hs k (by omega)
    have hu := u_pos
    exact budget_step (length_nonneg _) (length_nonneg _) hx.gain
      ((hx.bound hm).trans (add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (length_sub (X k) (x k)) (by positivity))) le_rfl)) hA hE

/-- The forward bound in Appendix A.7 before replacing the geometric sum
by 5/2. The two transforms together have 2m complex coordinates. -/
theorem forward_geometric {k : ℕ} {x X : ℕ → Vec m}
    (ha : length (x 0) ≤ 130) (h0 : X 0 = x 0)
    (hs : ∀ i < k, ForwardStep (x i) (x (i + 1)) (X i) (X (i + 1))) :
    length (X k - x k) / Real.sqrt (2 ^ k) ≤
      130 * ((1 + u)^k - 1) + Real.sqrt (2 * m) * (3 * u) * (1 + u)^k *
        FFTSeries.discounts k := by
  have hu := u_pos
  refine FFTSeries.forward hu.le (by positivity) (fun i => length (X i - x i)) ?_ ?_
  · simp [h0, length]
  intro i hi
  have hx : length (x i) ≤ Real.sqrt (2 ^ i) * 130 := by
    rw [forward_gain (fun j hj => hs j (lt_trans hj hi))]
    exact mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg _)
  have hX := (length_sub (X i) (x i)).trans (add_le_add le_rfl hx)
  exact (hs i hi).bound_dim.trans
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hX (by positivity))) le_rfl)

theorem forward_error {k : ℕ} {x X : ℕ → Vec m}
    (hm : m ≤ 512) (hk : k ≤ 9) (ha : length (x 0) ≤ 130) (h0 : X 0 = x 0)
    (hs : ∀ i < k, ForwardStep (x i) (x (i + 1)) (X i) (X (i + 1))) :
    length (X k - x k) < E := by
  have hu := u_pos
  have h₁ : Real.sqrt (2 * m) ≤ 32 := by
    apply (Real.sqrt_le_left (by norm_num)).mpr
    linarith [show (m : ℝ) ≤ 512 by exact_mod_cast hm]
  have h₂ : Real.sqrt ((2 : ℝ)^k) ≤ 23 :=
    (Real.sqrt_le_left (by norm_num)).mpr ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk).trans
      (by norm_num))
  have hp := pow_le_pow_right₀ (show 1 ≤ 1+u by linarith) hk
  have h₃ := FFTSeries.discounts_nonneg k
  have h₄ := (FFTSeries.discounts_lt k).le
  have hb : length (X k - x k) / Real.sqrt (2 ^ k) ≤
      130 * ((1 + u)^9 - 1) + 32 * (3 * u) * (1 + u)^9 * (5 / 2) := by
    refine (forward_geometric ha h0 hs).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub hp le_rfl) (by norm_num))
      (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by positivity)) hp
        (by positivity) (by positivity)) h₄ h₃ (by positivity))
  rw [div_le_iff₀ (by positivity)] at hb
  refine hb.trans_lt ((mul_le_mul_of_nonneg_left h₂ ?_).trans_lt ?_)
  all_goals norm_num [u, E]

private theorem inverse_coeff :
    0 ≤ (1 - u) / Real.sqrt 2 ∧ (1 - u) / Real.sqrt 2 ≤ (1 + u) / Real.sqrt 2 ∧
      (1 + u) / Real.sqrt 2 ≤ 3 / 4 := by
  have h : (7 : ℝ) / 5 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  refine ⟨div_nonneg (by norm_num [u]) (Real.sqrt_nonneg _),
    div_le_div_of_nonneg_right (by norm_num [u]) (Real.sqrt_nonneg _), ?_⟩
  rw [div_le_iff₀ (by positivity)]
  norm_num [u]
  linarith

private theorem inverse_lower_step {a b c : ℝ} {k : ℕ} (hc : 0 ≤ c)
    (ha : (1 - k * u) * c - 552 * u ≤ a)
    (hb : (1 - u) / Real.sqrt 2 * a - 138 * u ≤ b) :
    (1 - (k + 1 : ℕ) * u) * (c / Real.sqrt 2) - 552 * u ≤ b := by
  have hu := u_pos
  obtain ⟨h, h₁, h₂⟩ := inverse_coeff
  have hp := mul_le_mul_of_nonneg_left ha h
  have hq := mul_le_mul_of_nonneg_right (h₁.trans h₂) hu.le
  have hr : 0 ≤ (k : ℝ) * u ^ 2 * (c / Real.sqrt 2) := by positivity
  push_cast
  simp only [div_eq_mul_inv] at hp hq hr hb ⊢
  linarith

private theorem inverse_upper_step {a b c : ℝ} {k : ℕ} (hc : 0 ≤ c) (hk : k ≤ 9)
    (ha : a ≤ (1 + 2 * k * u) * c + 552 * u)
    (hb : b ≤ (1 + u) / Real.sqrt 2 * a + 138 * u) :
    b ≤ (1 + 2 * (k + 1 : ℕ) * u) * (c / Real.sqrt 2) + 552 * u := by
  have hu := u_pos
  obtain ⟨h, h₁, h₂⟩ := inverse_coeff
  have hp := mul_le_mul_of_nonneg_left ha (h.trans h₁)
  have hq := mul_le_mul_of_nonneg_right h₂ hu.le
  have hk' : 0 ≤ 1 - 2 * k * u := by
    have hh : (k : ℝ) ≤ 9 := by exact_mod_cast hk
    norm_num [u]
    linarith
  have hr := mul_nonneg hk' (show 0 ≤ u * (c / Real.sqrt 2) by positivity)
  push_cast
  simp only [div_eq_mul_inv] at hp hq hr hb ⊢
  linarith

/-- The two simultaneous inverse FFTs, with a uniform additive allowance
and a relative allowance linear in the number of stages. -/
theorem inverse_budget {k : ℕ} {Y : ℕ → Vec m} (hm : m ≤ 512) (hk : k ≤ 9)
    (hs : ∀ i < k, InverseStep (Y i) (Y (i + 1))) :
    (1 - k * u) * (length (Y 0) / Real.sqrt (2 ^ k)) - 552 * u ≤ length (Y k) ∧
    length (Y k) ≤ (1 + 2 * k * u) * (length (Y 0) / Real.sqrt (2 ^ k)) + 552 * u := by
  induction k with
  | zero =>
    simp only [pow_zero, Real.sqrt_one, div_one, Nat.cast_zero, mul_zero, zero_mul,
      sub_zero, add_zero, one_mul]
    constructor <;> linarith [u_pos]
  | succ k ih =>
    obtain ⟨ha, ha'⟩ := ih (by omega) (fun i hi => hs i (by omega))
    obtain ⟨hb, hb'⟩ := (hs k (by omega)).bound hm
    have hc := div_nonneg (length_nonneg (Y 0)) (Real.sqrt_nonneg ((2 : ℝ) ^ k))
    rw [pow_succ, Real.sqrt_mul (by positivity), show length (Y 0) / (Real.sqrt ((2 : ℝ) ^ k) * Real.sqrt 2) =
      (length (Y 0) / Real.sqrt ((2 : ℝ) ^ k)) / Real.sqrt 2 by ring]
    exact ⟨inverse_lower_step hc ha hb, inverse_upper_step hc (by omega) ha' hb'⟩

/-- Keep the relative perturbation (1+u)^k - 1 on both sides.
The additive errors satisfy 138u + (3/4) · 552u = 552u. -/
theorem inverse_geometric {k : ℕ} {Y : ℕ → Vec m} (hm : m ≤ 512)
    (hs : ∀ i < k, InverseStep (Y i) (Y (i + 1))) :
    (1 - ((1 + u)^k - 1)) * (length (Y 0) / Real.sqrt (2 ^ k)) - 552 * u < length (Y k) ∧
    length (Y k) < (1 + ((1 + u)^k - 1)) * (length (Y 0) / Real.sqrt (2 ^ k)) + 552 * u := by
  have hu := u_pos
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Real.sqrt_one, div_one]
    constructor <;> linarith
  | succ k ih =>
    obtain ⟨ha, hb⟩ := ih (fun i hi => hs i (by omega))
    obtain ⟨hl, hr⟩ := (hs k (by omega)).bound hm
    obtain ⟨_, h₁, h₂⟩ := inverse_coeff
    have h : 0 < (1 - u) / Real.sqrt 2 :=
      div_pos (by norm_num [u]) (by positivity)
    have hlo := mul_lt_mul_of_pos_left ha h
    have hup := mul_lt_mul_of_pos_left hb (h.trans_le h₁)
    have hlo' := mul_le_mul_of_nonneg_right (h₁.trans h₂) hu.le
    have hup' := mul_le_mul_of_nonneg_right h₂ hu.le
    have hk : 0 ≤ (1 + u)^k - 1 :=
      sub_nonneg.mpr (one_le_pow₀ (show 1 ≤ 1+u by linarith))
    have he := mul_nonneg (mul_nonneg hu.le hk)
      (div_nonneg (div_nonneg (length_nonneg (Y 0)) (Real.sqrt_nonneg ((2:ℝ)^k))) (Real.sqrt_nonneg 2))
    rw [pow_succ (1+u), pow_succ (2 : ℝ), Real.sqrt_mul (by positivity)]
    simp only [div_eq_mul_inv, mul_inv_rev] at hl hr hlo hup hlo' hup' he ⊢
    exact ⟨by linarith only [hl, hlo, hlo', he], by linarith only [hr, hup, hup']⟩

theorem inverse_relative_lt {k : ℕ} (hk : k ≤ 9) : (1 + u)^k - 1 < 10 * u := by
  have h₀ : 1 ≤ 1+u := by linarith [u_pos]
  exact (sub_le_sub (pow_le_pow_right₀ h₀ hk) le_rfl).trans_lt (by norm_num [u])

theorem inverse_gain {k : ℕ} {Y : ℕ → Vec m}
    (hm : m ≤ 512) (hk : k ≤ 9) (hkm : 2 ^ k = m)
    (hs : ∀ i < k, InverseStep (Y i) (Y (i + 1))) :
    (1 - 10 * u) * (length (Y 0) / Real.sqrt m) - 552 * u ≤ length (Y k) ∧
    length (Y k) ≤ (1 + 10 * u) * (length (Y 0) / Real.sqrt m) + 552 * u := by
  have h := inverse_geometric hm hs
  rw [show (2 : ℝ) ^ k = m by exact_mod_cast hkm] at h
  have he := (inverse_relative_lt hk).le
  have h0 := div_nonneg (length_nonneg (Y 0)) (Real.sqrt_nonneg (m : ℝ))
  exact ⟨le_trans (sub_le_sub (mul_le_mul_of_nonneg_right (sub_le_sub le_rfl he) h0) le_rfl) h.1.le,
    h.2.le.trans (add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl he) h0) le_rfl)⟩

end
end FalconQ64.Math.FullExpansion.Q32
