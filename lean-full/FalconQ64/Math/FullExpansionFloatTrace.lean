/-
Appendix A.7, scalar binary64 norm test. Bind the exact transform to the
specified roots and the measured norm to the elementary operation trace.
-/
import FalconQ64.Math.FullExpansionFloatDual
import FalconQ64.Math.FullExpansionFloatSum

set_option autoImplicit false
set_option exponentiation.threshold 2048

namespace FalconQ64.Math.FullExpansion.Binary64
noncomputable section

open FalconQ64.Spec.KeyDomain
open Q32 (Vec length radius radius_sq length_nonneg length_sq_radius Initial freq)

variable {n : ℕ} {f g F G : Poly n}

structure Trace (f g : Poly n) where
  k : ℕ
  count : 2 ^ k = n / 2
  x : ℕ → Vec (n / 2)
  X : ℕ → Vec (n / 2)
  Y : ℕ → Vec (n / 2)
  Z : Vec (n / 2)
  measured : ℝ
  start : X 0 = x 0
  forward : ∀ i < k, FwdStep (x i) (x (i+1)) (X i) (X (i+1))
  fourier : Q32.Fourier f g (x k)
  dual : DualStep (X k) (Y 0)
  inverse : ∀ i < k, InvStep (Y i) (Y (i+1))
  normalize : Normalize (Y k) Z
  sum : SquaredNorm Z measured

/-- Binary64 round-to-nearest of 16822.4121. The proof below uses just
the elementary rounding relation at the cutoff. -/
def cutoff : ℝ := 1156027356949355 / 2 ^ 36

theorem cutoff_round : Round (168224121 / 10000) cutoff := by
  norm_num [Round, cutoff, u, tiny]

def err : ℝ := 1 / 2 ^ 43
def allowance : ℝ := 2 ^ 21 * tiny

private theorem combine {A B C D : ℝ} (hA : 0 ≤ A)
    (hB : (1 - 16 * u) * A - 320000 * tiny ≤ B)
    (hC : (1 - 9 * loss) * B - 9 * additive ≤ C)
    (hD : (1 - 2 * u) * C - 92 * tiny ≤ D) :
    (1 - err) * A - allowance ≤ D := by
  have hu := u_pos
  have ha := additive_pos
  have ht := tiny_pos
  have h1 := mul_le_mul_of_nonneg_left hB (show 0 ≤ 1 - 9 * loss by norm_num [loss, u])
  have h2 : (1 - 9 * loss) * (1 - 16 * u) * A -
      (320000 * tiny + 9 * additive) ≤ C := by
    linarith [mul_nonneg loss_pos.le ht.le]
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - 2 * u by norm_num [u])
  have h4 : 1 - err ≤ (1 - 2 * u) * (1 - 9 * loss) * (1 - 16 * u) := by
    norm_num [err, loss, u]
  have h5 : 320000 * tiny + 9 * additive + 92 * tiny ≤ allowance := by
    norm_num [additive, allowance, tiny]
  linarith [mul_le_mul_of_nonneg_right h4 hA, mul_nonneg hu.le ht.le, mul_nonneg hu.le ha.le]

private theorem square_lower {A B : ℝ} (hA : 0 ≤ A)
    (hu : A ≤ 6000) (h : (1 - err) * A - allowance ≤ B) :
    (1 - 2 * err) * A ^ 2 - 12000 * allowance ≤ B ^ 2 := by
  have he : 0 ≤ err := by norm_num [err]
  have ht : 0 ≤ allowance := by norm_num [allowance, tiny]
  have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ 2 * A by positivity)
  have h1 := mul_le_mul_of_nonneg_right hu ht
  linarith [sq_nonneg (A - B)]

namespace Trace

variable (t : Trace f g) (h : Initial f g F G)

include h in
theorem count_bound : t.k ≤ 9 := by
  have h1 : 2 ^ t.k ≤ (2 : ℕ) ^ 9 := by rw [t.count]; have := h.deg; omega
  exact (pow_le_pow_iff_right₀ (by norm_num : 1 < (2 : ℕ))).mp h1

include h in
theorem initial_norm :
    length (t.x 0) = Real.sqrt ((sqNorm f : ℝ) + sqNorm g) := by
  have hm : n / 2 ≤ 512 := by have := h.deg; omega
  have h₁ := forward_gain hm t.forward
  have hp : 0 < scale t.k := lt_of_lt_of_le (by norm_num) (scale_one _)
  apply (mul_left_cancel₀ hp.ne')
  rw [← h₁, t.fourier.length_eq]
  have hn := Q32.freq_length_sq h.deg f g
  have hs : scale t.k = Real.sqrt (n / 2 : ℕ) := by
    unfold scale
    rw [show (2 : ℝ) ^ t.k = (n / 2 : ℕ) by exact_mod_cast t.count]
  rw [hs, ← Real.sqrt_mul (by positivity), ← hn, Real.sqrt_sq (length_nonneg _)]

include h in
theorem error_paper :
    length (t.X t.k - t.x t.k) ≤ Real.sqrt (n / 2 : ℕ) *
      (Real.sqrt ((sqNorm f : ℝ) + sqNorm g) * etaFFT + 1 / 2 ^ 960) := by
  rw [← t.initial_norm h]
  exact forward_paper (by have := h.deg; omega) (t.count_bound h) t.count t.start t.forward

include h in
theorem error : length (t.X t.k - t.x t.k) < 1 / 2 ^ 31 := by
  have hS : (sqNorm f : ℝ) + sqNorm g ≤ 16822 := by exact_mod_cast h.norm_le
  refine (t.error_paper h).trans_lt (forward_limit (by have := h.deg; omega) ?_)
  exact (Real.sqrt_le_left (by norm_num)).mpr (by linarith only [hS])

include h in
theorem norm_lower : (1 - err) * H f g - allowance ≤ length t.Z := by
  have hm : n / 2 ≤ 512 := by have := h.deg; omega
  exact combine (H_nonneg f g) (t.dual.lower h t.fourier (t.error h))
    (inverse_normalized hm (t.count_bound h) t.count t.inverse) (t.normalize.lower hm)

include h in
theorem measured_lower :
    (1 - 1 / 2 ^ 39) * Tmean n f g / (1 + 1 / 2 ^ 27) ^ 2 - 1 / 2 ^ 800 ≤ t.measured := by
  have hm : n / 2 ≤ 512 := by have := h.deg; omega
  have h1 := square_lower (H_nonneg f g) (H_le h) (t.norm_lower h)
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 - 1 / 2 ^ 41 by norm_num)
  have h3 := t.sum.lower hm
  have h4 : (1 : ℝ) - 1 / 2 ^ 39 ≤ (1 - 1 / 2 ^ 41) * (1 - 2 * err) := by
    norm_num [err]
  have h5 : (1 - 1 / 2 ^ 41) * (12000 * allowance) + 4096 * tiny ≤ 1 / 2 ^ 800 := by
    norm_num [allowance, tiny]
  rw [mul_div_assoc, ← show H f g ^ 2 = Tmean n f g / (1 + 1 / 2 ^ 27) ^ 2 from H_sq h]
  linarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg (H f g))]

include h in
theorem reference_of_rounded {c : ℝ} (hc : Round (168224121 / 10000) c)
    (hcut : t.measured < c) : Tmean n f g < 16822413 / 1000 := by
  have h1 : c ≤ 168224121 / 10000 + 1 / 2 ^ 36 := by
    unfold Round at hc
    have hh : u * |168224121 / 10000| + tiny ≤ 1 / 2 ^ 36 := by norm_num [u, tiny]
    linarith [(abs_le.mp hc).2]
  by_contra! hT
  apply (not_le_of_gt (hcut.trans_le h1))
  refine le_trans ?_ (t.measured_lower h)
  calc
    _ ≤ (1 - 1 / 2 ^ 39) * (16822413 / 1000) / (1 + 1 / 2 ^ 27) ^ 2 - 1 / 2 ^ 800 := by
      norm_num
    _ ≤ _ := sub_le_sub (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hT (by norm_num)) (by positivity)) le_rfl

include h in
theorem reference (hcut : t.measured < cutoff) :
    Tmean n f g < 16822413 / 1000 :=
  t.reference_of_rounded h cutoff_round hcut

include h in
theorem keyCond (hcut : t.measured < cutoff) : KeyCond n f g F G := by
  refine ⟨h.deg, h.ntru, h.boundF, h.boundG, h.norm_le, ?_⟩
  norm_num [Tstar]
  linarith [t.reference h hcut]

end Trace

end
end FalconQ64.Math.FullExpansion.Binary64
