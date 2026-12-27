/-
Loss at the attempt horizon used to answer at most 2^64 signing queries.
The numerical certificates include 2^(-200) bits for an ideal event of
probability at most 2^(-512). The probability estimate itself is separate.
-/
import FalconQ64.Cert.DirectLoss
import FalconQ64.Math.DirectTransfer

set_option autoImplicit false
set_option exponentiation.threshold 1024

namespace FalconQ64.Cert.QueryLoss

open FalconQ64.Spec.DirectSigner
open FalconQ64.Cert.DirectLoss

/-- The analysis stops after ⌈401 · 2^64 / 400⌉ candidate attempts. -/
def attemptLimit : ℕ := (401 * 2^64 + 399) / 400

theorem attemptLimit_eq : attemptLimit = 18492860933893825496 := by decide +kernel

/-- For λ ≤ 256 an additive probability of 2^(-512) costs at most 2^(-200) bits. -/
theorem ideal_with_tail (lam : ℝ) (hlam : lam ≤ 256) :
    (2 : ℝ) ^ (-lam) + (2 : ℝ) ^ (-(512 : ℝ)) ≤ (2 : ℝ) ^ (-(lam - 1/2^200)) := by
  have hgrow : 1 + (1 / 2^256 : ℝ) ≤ (2 : ℝ) ^ (1 / 2^200 : ℝ) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    linarith [Real.log_two_gt_d9, Real.add_one_le_exp (Real.log 2 * (1 / 2^200 : ℝ))]
  have htail : (2 : ℝ) ^ (-(512 : ℝ)) ≤ (2 : ℝ) ^ (-lam) * (1 / 2^256) := by
    calc
      _ = (2 : ℝ) ^ (-(256 : ℝ)) * (1 / 2^256) := by
        rw [show -(512 : ℝ) = -256 + (-256) by norm_num, Real.rpow_add (by norm_num)]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hlam)) (by positivity)
  calc
    _ ≤ (2 : ℝ) ^ (-lam) * (1 + 1 / 2^256) := by
      rw [mul_add, mul_one]
      exact add_le_add le_rfl htail
    _ ≤ (2 : ℝ) ^ (-lam) * (2 : ℝ) ^ (1 / 2^200 : ℝ) :=
      mul_le_mul_of_nonneg_left hgrow (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      ring

/-- Endpoint λ = 128, including the stopping correction. -/
theorem query_loss_512_sharp :
    directLoss 512 attemptLimit + (1 : ℝ)/2^200 < 170810 / 10^6 := by
  rw [directLoss_512_form, attemptLimit_eq, ← lt_sub_iff_add_lt]
  refine lt_of_le_of_lt (replace_bound _ _ _ _ _ _ (0.6931471803 : ℝ) _ _ (by positivity)
    (by norm_num) (directDelta_nonneg _) directDelta_le_512 (by norm_num) Real.log_two_gt_d9.le
    (by positivity) le_rfl) ?_
  norm_num [directXNum, deltaUp512]

/-- Endpoint λ = 256, including the stopping correction. -/
theorem query_loss_1024_sharp :
    directLoss 1024 attemptLimit + (1 : ℝ)/2^200 < 447852 / 10^6 := by
  rw [directLoss_1024_form, attemptLimit_eq, ← lt_sub_iff_add_lt]
  refine lt_of_le_of_lt (replace_bound _ _ _ _ _ _ (0.6931471803 : ℝ) _ _ (by positivity)
    (by norm_num) (directDelta_nonneg _) directDelta_le_1024 (by norm_num) Real.log_two_gt_d9.le
    (by positivity) le_rfl) ?_
  norm_num [directXNum, deltaUp1024]

/-- Uniform bound throughout the degree-specific range of ideal security levels. -/
theorem query_loss_le (n : ℕ) (hn : n = 512 ∨ n = 1024) (lam : ℝ)
    (hlam : lam ≤ Math.ForgeryBound.lamTable n) :
    directLossAt n attemptLimit lam + (1 : ℝ)/2^200 ≤
      (if n = 512 then (171 : ℝ)/1000 else 448/1000) - 1/8192 := by
  have hmono : directLossAt n attemptLimit lam ≤ directLoss n attemptLimit := by
    rw [directLoss_eq_at]
    exact Math.DirectTransfer.directLossAt_mono n attemptLimit hlam
  refine (add_le_add hmono le_rfl).trans ?_
  rcases hn with rfl | rfl
  · rw [ite_eq_left rfl]
    exact query_loss_512_sharp.le.trans (by norm_num)
  · rw [ite_eq_right (by norm_num)]
    exact query_loss_1024_sharp.le.trans (by norm_num)

/-- The remaining rounding margin covers the probability of an irregular Rust
transcript over the enlarged horizon. -/
theorem absorb_irregular (n : ℕ) (lam p : ℝ) (hlevel : lam ≤ 256)
    (hp : p ≤ (2 : ℝ) ^ (-(lam - (directLossLimit n - 1/8192))) +
      (2 : ℝ) ^ (-(1718 : ℝ))) :
    p ≤ (2 : ℝ) ^ (-(lam - directLossLimit n)) := by
  have hlimit : 0 ≤ directLossLimit n - 1 / 8192 := by
    unfold directLossLimit; split_ifs <;> norm_num
  let q := (2 : ℝ) ^ (-(lam - (directLossLimit n - 1 / 8192)))
  have hq : (2 : ℝ) ^ (-(256 : ℝ)) ≤ q :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hlog := Real.log_two_gt_d9
  have hgrow : 1 + (1 / 16384 : ℝ) ≤ (2 : ℝ) ^ (1 / 8192 : ℝ) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    linarith [Real.add_one_le_exp (Real.log 2 * (1 / 8192 : ℝ))]
  have htail : (2 : ℝ) ^ (-(1718 : ℝ)) ≤ q * (1 / 16384 : ℝ) := by
    calc
      _ ≤ (2 : ℝ) ^ (-(270 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = (2 : ℝ) ^ (-(256 : ℝ)) * (1 / 16384 : ℝ) := by
        rw [show -(270 : ℝ) = -256 + (-14) by norm_num, Real.rpow_add (by norm_num)]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right hq (by norm_num)
  calc
    _ ≤ q + (2 : ℝ) ^ (-(1718 : ℝ)) := hp
    _ ≤ q * (1 + (1 / 16384 : ℝ)) := by linarith [htail]
    _ ≤ q * (2 : ℝ) ^ (1 / 8192 : ℝ) := mul_le_mul_of_nonneg_left hgrow (by dsimp [q]; positivity)
    _ = _ := by
      dsimp [q]
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      ring

theorem irregular_le :
    (attemptLimit : ℝ) * (2:ℝ)^(-(1783:ℝ)) ≤ (2:ℝ)^(-(1718:ℝ)) := by
  rw [show -(1718:ℝ) = (65:ℕ) + -(1783:ℝ) by norm_num, Real.rpow_add (by norm_num),
    Real.rpow_natCast, attemptLimit_eq]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end FalconQ64.Cert.QueryLoss
