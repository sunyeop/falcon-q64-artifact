/-
Full paper b4413e1, Theorem 5 and Table direct-loss.

The two per-attempt bounds x and y are in nats. The analysis charges the
retry tail and reconstruction together, before either Hölder transfer.
All endpoints below are checked by Lean over exact rational bounds.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option exponentiation.threshold 1024

namespace FalconQ64.Cert.FullQueryLoss

/-- Number of attempts used for the comparison of at most 2^64 signed queries. -/
def window : ℕ := (401 * 2^64 + 399) / 400

theorem window_eq : window = 18492860933893825496 := by decide +kernel

noncomputable def omegaB (β : ℝ) : ℝ := 1 - 1 / β

noncomputable def omegaT (γ β : ℝ) : ℝ := (1 - 1 / γ) * omegaB β

noncomputable def lossLimit (n : ℕ) : ℝ := if n = 512 then 198 / 1000 else 560 / 1000

/-- Additive event probability charged on the ideal side at the comparison window. -/
noncomputable def correction (ε : ℝ) : ℝ := (2 : ℝ)^(-(512 : ℝ)) + window * ε

/-- Formula in the proof of Theorem 5, in bits. -/
noncomputable def loss (γ β lam x y ε : ℝ) : ℝ :=
  (1 - omegaT γ β) * lam +
  omegaT γ β * (window * x / Real.log 2) +
  omegaB β * (window * y / Real.log 2) +
  omegaT γ β * (2 : ℝ)^lam / Real.log 2 * correction ε

theorem omegaB_mem {β : ℝ} (hβ : 1 < β) : 0 ≤ omegaB β ∧ omegaB β ≤ 1 := by
  have h0 : 0 < β := by linarith
  have h1 : 1 / β ≤ 1 := (div_le_one h0).mpr hβ.le
  unfold omegaB
  constructor <;> linarith [one_div_pos.mpr h0]

theorem omegaT_mem {γ β : ℝ} (hγ : 1 < γ) (hβ : 1 < β) :
    0 ≤ omegaT γ β ∧ omegaT γ β ≤ 1 := by
  have a := omegaB_mem hγ
  have b := omegaB_mem hβ
  exact ⟨mul_nonneg a.1 b.1, (mul_le_mul a.2 b.2 b.1 zero_le_one).trans_eq (one_mul _)⟩

theorem loss_mono {γ β lam lam' x y ε : ℝ} (hγ : 1 < γ) (hβ : 1 < β)
    (hε : 0 ≤ ε) (h : lam ≤ lam') : loss γ β lam x y ε ≤ loss γ β lam' x y ε := by
  obtain ⟨h0, h1⟩ := omegaT_mem hγ hβ
  have hc : 0 ≤ correction ε := by unfold correction; positivity
  have hl : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  unfold loss
  refine add_le_add (add_le_add (add_le_add ?_ le_rfl) le_rfl) ?_
  · exact mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h1)
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) h) h0) hl) hc

/-- One exponential bound for the extra mass from both exceptional events. -/
theorem add_correction (lam ε : ℝ) :
    (2 : ℝ)^(-lam) + correction ε ≤
      (2 : ℝ)^(-lam + (2 : ℝ)^lam / Real.log 2 * correction ε) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcancel : (2 : ℝ)^(-lam) * (2 : ℝ)^lam = 1 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  have hpow : (2 : ℝ)^((2 : ℝ)^lam / Real.log 2 * correction ε) =
      Real.exp ((2 : ℝ)^lam * correction ε) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    field_simp
  rw [Real.rpow_add (by norm_num), hpow]
  calc
    _ = (2 : ℝ)^(-lam) * ((2 : ℝ)^lam * correction ε + 1) := by
      rw [mul_add, ← mul_assoc, hcancel]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)

/-- Applying the two Hölder exponents to the ideal probability including
both extra terms gives exactly the loss expression of the paper. -/
theorem exponent_bound {γ β lam x y ε : ℝ} (hγ : 1 < γ) (hβ : 1 < β) (hε : 0 ≤ ε) :
    (2 : ℝ)^((1 - 1 / β) * (window * y / Real.log 2) +
      (1 - 1 / β) * (1 - 1 / γ) * (window * x / Real.log 2)) *
      ((2 : ℝ)^(-lam) + correction ε)^((1 - 1 / γ) * (1 - 1 / β)) ≤
    (2 : ℝ)^(-(lam - loss γ β lam x y ε)) := by
  refine le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by unfold correction; positivity) (add_correction lam ε)
      (omegaT_mem hγ hβ).1) (by positivity)) ?_
  rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
  apply le_of_eq
  congr 1
  unfold loss omegaT omegaB
  ring

/-- Clearing the positive logarithm leaves a linear inequality in ln 2.
This also checks the factor on the early-stopping correction. -/
theorem loss_lt_iff (γ β lam x y ε L : ℝ) :
    loss γ β lam x y ε < L ↔
      omegaT γ β * (window * x) + omegaB β * (window * y) +
        omegaT γ β * (2 : ℝ)^lam * correction ε <
      (L - (1 - omegaT γ β) * lam) * Real.log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold loss
  rw [← div_lt_iff₀ hl]
  ring_nf
  constructor <;> intro h <;> linarith

/-- All entries of the loss table, evaluated with the degree-specific
parameters, including the bound on the correction in its proof. -/
def Row (γ β lam x y ε t b level tree block total : ℝ) : Prop :=
  window * x / Real.log 2 < t ∧ window * y / Real.log 2 < b ∧
  (1 - omegaT γ β) * lam < level ∧
  omegaT γ β * (window * x / Real.log 2) < tree ∧
  omegaB β * (window * y / Real.log 2) < block ∧
  omegaT γ β * (2 : ℝ)^lam * correction ε / Real.log 2 < 1 / 2^255 ∧
  loss γ β lam x y ε < total

theorem row_512 :
    Row 5120 2680 128 (67355 / 2^86) (2 * 512 * (9 / 2^81)) ((2 : ℝ)^(-(871 : ℝ)))
      0.02323 0.10170 0.07276 0.02322 0.10166 0.197620 := by
  have hl := Real.log_two_gt_d9
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold Row
  rw [loss_lt_iff]
  norm_num [window_eq, correction, omegaT, omegaB, Real.rpow_neg, ← mul_div_assoc,
    div_mul_eq_mul_div, div_lt_iff₀ hp]
  repeat' apply And.intro
  all_goals linarith only [hl]

theorem row_1024 :
    Row 1664 3840 256 (458394 / 2^86) (2 * 1024 * (8 / 2^81)) ((2 : ℝ)^(-(870 : ℝ)))
      0.15807 0.18079 0.22048 0.15793 0.18075 0.559144 := by
  have hl := Real.log_two_gt_d9
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold Row
  rw [loss_lt_iff]
  norm_num [window_eq, correction, omegaT, omegaB, Real.rpow_neg, ← mul_div_assoc,
    div_mul_eq_mul_div, div_lt_iff₀ hp]
  repeat' apply And.intro
  all_goals linarith only [hl]

/-- The last 1/8192 bit of rounding covers a discrepancy probability as
large as 2^(-270), uniformly in the paper's range of security levels. -/
theorem absorb (n : ℕ) (lam p : ℝ) (hlevel : lam ≤ 256)
    (hp : p ≤ (2 : ℝ)^(-(lam - (lossLimit n - 1 / 8192))) + (2 : ℝ)^(-(270 : ℝ))) :
    p ≤ (2 : ℝ)^(-(lam - lossLimit n)) := by
  have hlimit : 0 ≤ lossLimit n - 1 / 8192 := by
    unfold lossLimit; split <;> norm_num
  let q := (2 : ℝ)^(-(lam - (lossLimit n - 1 / 8192)))
  have hq : (2 : ℝ)^(-(256 : ℝ)) ≤ q :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hgrow : 1 + (1 / 16384 : ℝ) ≤ (2 : ℝ)^(1 / 8192 : ℝ) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    linarith [Real.log_two_gt_d9, Real.add_one_le_exp (Real.log 2 * (1 / 8192 : ℝ))]
  have htail : (2 : ℝ)^(-(270 : ℝ)) ≤ q * (1 / 16384 : ℝ) := by
    calc
      _ = (2 : ℝ)^(-(256 : ℝ)) * (1 / 16384 : ℝ) := by
        rw [show -(270 : ℝ) = -256 + (-14) by norm_num, Real.rpow_add (by norm_num)]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right hq (by norm_num)
  calc
    _ ≤ q + (2 : ℝ)^(-(270 : ℝ)) := hp
    _ ≤ q * (1 + (1 / 16384 : ℝ)) := by linarith
    _ ≤ q * (2 : ℝ)^(1 / 8192 : ℝ) :=
      mul_le_mul_of_nonneg_left hgrow (by dsimp [q]; positivity)
    _ = _ := by
      dsimp [q]
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      ring

theorem absorb_irregular (n : ℕ) (lam p : ℝ) (hlevel : lam ≤ 256)
    (hp : p ≤ (2 : ℝ)^(-(lam - (lossLimit n - 1 / 8192))) + (2 : ℝ)^(-(1718 : ℝ))) :
    p ≤ (2 : ℝ)^(-(lam - lossLimit n)) :=
  absorb n lam p hlevel (hp.trans (add_le_add le_rfl
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))))

end FalconQ64.Cert.FullQueryLoss
