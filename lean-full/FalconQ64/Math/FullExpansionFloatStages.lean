/-
Appendix A.7. Accumulation of the scalar-operation errors over at most
nine stages. The final inverse normalization by m is rounded separately.
-/
import FalconQ64.Math.FullExpansionFloatButterfly

set_option autoImplicit false
set_option exponentiation.threshold 2048

namespace FalconQ64.Math.FullExpansion.Binary64
noncomputable section

open Q32 (Vec length length_nonneg length_dist length_sub length_add length_scale
  radius radius_nonneg radius_sq sqrt_m_le)

variable {m k : ℕ}

def scale (i : ℕ) : ℝ := Real.sqrt ((2 : ℝ) ^ i)

theorem scale_succ (i : ℕ) : scale (i+1) = Real.sqrt 2 * scale i := by
  unfold scale
  rw [pow_succ', Real.sqrt_mul (by norm_num)]

theorem scale_one (i : ℕ) : 1 ≤ scale i := by
  apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
  simpa using one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := i)

def fee : ℝ := 131 * loss + additive

theorem loss_pos : 0 < loss := by norm_num [loss, u]
theorem additive_pos : 0 < additive := by norm_num [additive, tiny]
theorem fee_pos : 0 < fee := by unfold fee; linarith [loss_pos, additive_pos]

theorem FwdStep.budget {x y X Y : Vec m} (hs : FwdStep x y X Y) (hm : m ≤ 512)
    (hk : k ≤ 9) (ha : length x ≤ scale k * 130)
    (he : length (X - x) ≤ scale k * (k * fee)) :
    length y ≤ scale (k+1) * 130 ∧ length (Y - y) ≤ scale (k+1) * ((k+1 : ℕ) * fee) := by
  have hf := fee_pos
  have hs0 := scale_one k
  have hsp : 0 ≤ scale k := by linarith
  have hbig : k * fee ≤ 1 := by
    have hk' : (k : ℝ) ≤ 9 := by exact_mod_cast hk
    exact (mul_le_mul_of_nonneg_right hk' hf.le).trans (by norm_num [fee, loss, u, additive, tiny])
  have hX : length X ≤ scale k * 131 := by
    linarith [length_sub X x, mul_le_mul_of_nonneg_left hbig hsp]
  obtain ⟨hy, hY⟩ := hs.bounds hm
  rw [scale_succ, hy, Nat.cast_add, Nat.cast_one]
  have hl := loss_pos
  constructor
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg _)
  · have h1 := mul_le_mul_of_nonneg_left hX (show 0 ≤ Real.sqrt 2 * loss by positivity)
    have h2 := mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg 2)
    have h3 := mul_le_mul_of_nonneg_right (scale_one (k + 1)) additive_pos.le
    rw [scale_succ] at h3
    unfold fee at h2 ⊢
    linarith

theorem forward_budget {x X : ℕ → Vec m} (hm : m ≤ 512) (hk : k ≤ 9)
    (h0 : X 0 = x 0) (ha : length (x 0) ≤ 130)
    (hs : ∀ i < k, FwdStep (x i) (x (i+1)) (X i) (X (i+1))) :
    length (x k) ≤ scale k * 130 ∧ length (X k - x k) ≤ scale k * (k * fee) := by
  induction k with
  | zero => simpa [h0, scale, length] using ha
  | succ k ih =>
    obtain ⟨hx, he⟩ := ih (by omega) (fun i hi => hs i (by omega))
    exact (hs k (by omega)).budget hm (by omega) hx he

theorem forward_gain {x X : ℕ → Vec m} (hm : m ≤ 512)
    (hs : ∀ i < k, FwdStep (x i) (x (i+1)) (X i) (X (i+1))) :
    length (x k) = scale k * length (x 0) := by
  induction k with
  | zero => simp [scale]
  | succ k ih =>
    rw [((hs k (by omega)).bounds hm).1, ih (fun i hi => hs i (by omega)),
      scale_succ, mul_assoc]

/-- Relative FFT error for the scalar arithmetic in A.7. -/
def etaFFT : ℝ := (1 + loss)^9 - 1

/-- Retain the input norm and the additive term separately. -/
theorem forward_geometric {x X : ℕ → Vec m} (hm : m ≤ 512)
    (h0 : X 0 = x 0)
    (hs : ∀ i < k, FwdStep (x i) (x (i+1)) (X i) (X (i+1))) :
    length (X k - x k) / scale k ≤
      length (x 0) * ((1 + loss)^k - 1) + additive * (1 + loss)^k * FFTSeries.discounts k := by
  refine FFTSeries.forward loss_pos.le additive_pos.le (fun i => length (X i - x i)) ?_ ?_
  · simp [h0, length]
  intro i hi
  have hX := length_sub (X i) (x i)
  rw [forward_gain hm (fun j hj => hs j (lt_trans hj hi))] at hX
  have h₁ := mul_le_mul_of_nonneg_left hX
    (mul_nonneg (Real.sqrt_nonneg 2) loss_pos.le)
  unfold scale at h₁
  linarith only [h₁, ((hs i hi).bounds hm).2]

theorem forward_paper {x X : ℕ → Vec m} (hm : m ≤ 512) (hk : k ≤ 9)
    (hkm : 2 ^ k = m) (h0 : X 0 = x 0)
    (hs : ∀ i < k, FwdStep (x i) (x (i+1)) (X i) (X (i+1))) :
    length (X k - x k) ≤ Real.sqrt m * (length (x 0) * etaFFT + 1 / 2 ^ 960) := by
  have h := forward_geometric hm h0 hs
  have hd := loss_pos
  have ha := additive_pos
  have hp := pow_le_pow_right₀ (show 1 ≤ 1+loss by linarith) hk
  have he : additive * (1 + loss)^k * FFTSeries.discounts k ≤ 1 / 2 ^ 960 := by
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hp ha.le) (FFTSeries.discounts_lt k).le
      (FFTSeries.discounts_nonneg k) (by positivity)) ?_
    norm_num [additive, tiny, loss, u]
  have ht : scale k = Real.sqrt m := by
    unfold scale
    rw [show (2 : ℝ) ^ k = m by exact_mod_cast hkm]
  rw [← ht, mul_comm (scale k), ← div_le_iff₀ (lt_of_lt_of_le (by norm_num) (scale_one _))]
  exact h.trans (add_le_add
    (mul_le_mul_of_nonneg_left (sub_le_sub hp le_rfl) (length_nonneg _)) he)

theorem forward_limit {a : ℝ} (hm : m ≤ 512) (ha : a ≤ 130) :
    Real.sqrt m * (a * etaFFT + 1 / 2 ^ 960) < 1 / 2 ^ 31 := by
  have hη : 0 ≤ etaFFT := by norm_num [etaFFT, loss, u]
  have h₁ := add_le_add (mul_le_mul_of_nonneg_right ha hη)
    (le_refl ((1:ℝ) / 2 ^ 960))
  refine (mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg m)).trans_lt ?_
  refine (mul_le_mul_of_nonneg_right (sqrt_m_le hm) (by positivity)).trans_lt ?_
  norm_num [etaFFT, loss, u]

theorem forward_error {x X : ℕ → Vec m} (hm : m ≤ 512) (hk : k ≤ 9)
    (hkm : 2 ^ k = m) (h0 : X 0 = x 0) (ha : length (x k) ≤ Real.sqrt m * 130)
    (hs : ∀ i < k, FwdStep (x i) (x (i+1)) (X i) (X (i+1))) :
    length (X k - x k) < 1 / 2 ^ 31 := by
  have ht : scale k = Real.sqrt m := by unfold scale; rw [show (2 : ℝ) ^ k = m by exact_mod_cast hkm]
  have hp : 0 < scale k := lt_of_lt_of_le (by norm_num) (scale_one _)
  rw [forward_gain hm hs, ← ht] at ha
  exact (forward_paper hm hk hkm h0 hs).trans_lt (forward_limit hm ((mul_le_mul_iff_right₀ hp).mp ha))

theorem inverse_budget {Y : ℕ → Vec m} (hm : m ≤ 512)
    (hs : ∀ i < k, InvStep (Y i) (Y (i+1))) :
    scale k * ((1 - k * loss) * length (Y 0) - k * additive) ≤ length (Y k) := by
  induction k with
  | zero => simp [scale]
  | succ k ih =>
    have h0 := ih (fun i hi => hs i (by omega))
    have h1 := (hs k (by omega)).lower hm
    have hl := loss_pos
    have had := additive_pos
    have hA := length_nonneg (Y 0)
    have h2 := mul_le_mul_of_nonneg_left h0
      (show 0 ≤ Real.sqrt 2 * (1 - loss) by
        exact mul_nonneg (Real.sqrt_nonneg _) (by norm_num [loss, u]))
    have h3 := mul_le_mul_of_nonneg_right (scale_one (k + 1)) had.le
    rw [scale_succ] at h3 ⊢
    have hm0 : 0 ≤ scale k := le_trans (by norm_num) (scale_one k)
    have h4 : 0 ≤ Real.sqrt 2 * scale k * k * loss ^ 2 * length (Y 0) := by positivity
    have h5 : 0 ≤ Real.sqrt 2 * scale k * k * loss * additive := by positivity
    push_cast
    linarith

theorem inverse_normalized {Y : ℕ → Vec m} (hm : m ≤ 512) (hk : k ≤ 9)
    (hkm : 2 ^ k = m) (hs : ∀ i < k, InvStep (Y i) (Y (i+1))) :
    (1 - 9 * loss) * (length (Y 0) / Real.sqrt m) - 9 * additive ≤ length (Y k) / m := by
  have hl := loss_pos
  have ha := additive_pos
  have hm1 : 1 ≤ Real.sqrt m := by simpa [scale, ← hkm] using scale_one k
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by rw [← hkm]; positivity)
  have hm2 := Real.sq_sqrt hm'.le
  have hmp : 0 < Real.sqrt m := by positivity
  have hi := inverse_budget hm hs
  rw [scale, show (2 : ℝ) ^ k = m by exact_mod_cast hkm] at hi
  have hk' : (k : ℝ) ≤ 9 := by exact_mod_cast hk
  have h0 := length_nonneg (Y 0)
  have h1 := mul_le_mul_of_nonneg_right hk'
    (show 0 ≤ Real.sqrt m * loss * length (Y 0) by positivity)
  have h2 := mul_le_mul_of_nonneg_right hk' (show 0 ≤ Real.sqrt m * additive by positivity)
  have h3 := mul_le_mul_of_nonneg_right
    (show Real.sqrt m ≤ (m : ℝ) by nlinarith) ha.le
  have h4 : length (Y 0) / Real.sqrt m * m = Real.sqrt m * length (Y 0) := by
    calc
      _ = length (Y 0) / Real.sqrt m * (Real.sqrt m * Real.sqrt m) := by rw [← sq, hm2]
      _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hmp.ne', mul_comm]
  rw [le_div_iff₀ hm', sub_mul, mul_assoc (1 - 9 * loss), h4]
  linarith

def normalized (x : Vec m) : Vec m := fun p => ((1 / (m : ℝ) : ℝ) : ℂ) * x p

def Normalize (x y : Vec m) : Prop := ∀ p, RoundPair (normalized x p) (y p)

theorem Normalize.lower {x y : Vec m} (h : Normalize x y) (hm : m ≤ 512) :
    (1 - 2 * u) * (length x / m) - 92 * tiny ≤ length y := by
  have hu := u_pos
  have ht := tiny_pos
  have h0 : length (normalized x) = length x / m := by
    unfold normalized
    rw [length_scale _ _ (by positivity)]
    ring
  have h1 : length (y - normalized x) ≤ 2 * u * length (normalized x) + 92 * tiny := by
    have h2 := Q32.length_triangle (y - normalized x)
      (fun p => ((2 * u : ℝ) : ℂ) * normalized x p)
      (fun _ => ((2 * tiny : ℝ) : ℂ)) (fun p => by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (by positivity), abs_of_pos (by positivity)]
        exact (h p).error)
    rw [length_scale _ _ (by positivity), Q32.length_constant,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h2
    have h3 : Real.sqrt (2 * m) ≤ 32 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith [show (m : ℝ) ≤ 512 by exact_mod_cast hm]
    linarith [mul_le_mul_of_nonneg_right h3 ht.le]
  have h2 := length_sub (normalized x) y
  have he : length (normalized x - y) = length (y - normalized x) := by
    simp only [length, Pi.sub_apply, norm_sub_rev (normalized _ _) (y _)]
  rw [he] at h2
  rw [← h0]
  linarith

end
end FalconQ64.Math.FullExpansion.Binary64
