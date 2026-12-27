/-
Outward rounding of the loss table in b4413e1. Each pre-rounded
quantity lies strictly between the displayed decimal and its predecessor
at the same precision. This supplements the upper bounds used in the
proof and does not depend on the output of check80.py.
-/
import FalconQ64.Cert.FullQueryLoss

set_option autoImplicit false
set_option exponentiation.threshold 1024

namespace FalconQ64.Cert.FullQueryLoss

/-- Matching lower endpoints for the corrected exponential comparison. -/
theorem lt_loss_iff (γ β lam x y ε L : ℝ) :
    L < loss γ β lam x y ε ↔
      (L - (1 - omegaT γ β) * lam) * Real.log 2 <
        omegaT γ β * (window * x) + omegaB β * (window * y) +
          omegaT γ β * (2 : ℝ)^lam * correction ε := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold loss
  rw [← lt_div_iff₀ hl]
  ring_nf
  constructor <;> intro h <;> linarith

/-- The T, B, level, tree and sampler columns use five decimal places.
The total uses six. Row includes the strict upper bound on the last
correction and all six strict upper endpoints. -/
def RoundedRow (γ β lam x y ε t b level tree block total : ℝ) : Prop :=
  Row γ β lam x y ε t b level tree block total ∧
  t - 0.00001 < window * x / Real.log 2 ∧
  b - 0.00001 < window * y / Real.log 2 ∧
  level - 0.00001 < (1 - omegaT γ β) * lam ∧
  tree - 0.00001 < omegaT γ β * (window * x / Real.log 2) ∧
  block - 0.00001 < omegaB β * (window * y / Real.log 2) ∧
  total - 0.000001 < loss γ β lam x y ε

theorem rounded_512 :
    RoundedRow 5120 2680 128 (67355 / 2^86) (2 * 512 * (9 / 2^81)) ((2 : ℝ)^(-(871 : ℝ)))
      0.02323 0.10170 0.07276 0.02322 0.10166 0.197620 := by
  refine ⟨row_512, ?_⟩
  have hl := Real.log_two_lt_d9
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [lt_loss_iff]
  norm_num [window_eq, correction, omegaT, omegaB, Real.rpow_neg, ← mul_div_assoc,
    div_mul_eq_mul_div, lt_div_iff₀ hp]
  repeat' apply And.intro
  all_goals linarith only [hl]

theorem rounded_1024 :
    RoundedRow 1664 3840 256 (458394 / 2^86) (2 * 1024 * (8 / 2^81)) ((2 : ℝ)^(-(870 : ℝ)))
      0.15807 0.18079 0.22048 0.15793 0.18075 0.559144 := by
  refine ⟨row_1024, ?_⟩
  have hl := Real.log_two_lt_d9
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [lt_loss_iff]
  norm_num [window_eq, correction, omegaT, omegaB, Real.rpow_neg, ← mul_div_assoc,
    div_mul_eq_mul_div, lt_div_iff₀ hp]
  repeat' apply And.intro
  all_goals linarith only [hl]

/-- The value lies strictly between two consecutive grid points. -/
def Printed (places m : ℕ) (x : ℝ) : Prop :=
  (m : ℝ) - 1 < x * 10^places ∧ x * 10^places < m

theorem Printed.ceil {places m : ℕ} {x : ℝ} (h : Printed places m x) :
    ⌈x * 10^places⌉ = (m : ℤ) := by
  rw [Int.ceil_eq_iff, Int.cast_natCast]
  exact ⟨h.1, h.2.le⟩

open FalconQ64.Spec.DirectSigner (directGamma directEps)
open FalconQ64.Math
open FalconQ64.Math.CandidateDist (degOf degOf_512 degOf_1024)

private theorem endpoint {γ β lam x y ε t b level tree block total : ℝ} {m : ℕ}
    (h : RoundedRow γ β lam x y ε t b level tree block total)
    (hm : total * 10^6 = m) :
    Printed 6 m (loss γ β lam x y ε) := by
  have lo := h.2.2.2.2.2.2
  have hi := h.1.2.2.2.2.2.2
  unfold Printed
  rw [← hm]
  constructor <;> linarith only [lo, hi]

/-- The last column at the prescribed endpoints, in bits. -/
theorem queryLoss_display (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    Printed 6 (if n = 512 then 197620 else 559144) (queryLoss n (ForgeryBound.lamTable n)) ∧
      Printed 3 (if n = 512 then 198 else 560) (queryLoss n (ForgeryBound.lamTable n)) := by
  rcases hn with rfl | rfl
  · have h : Printed 6 197620 (queryLoss 512 (ForgeryBound.lamTable 512)) := by
      unfold queryLoss leafBudget
      rw [degOf_512, directEps, ite_eq_left rfl, ForgeryBound.lamTable, ite_eq_left rfl]
      simpa only [directGamma, FullLeaf.betaN, FullGaussian.xHat, FullGaussian.xNum, FullLeaf.delta,
        Nat.cast_ofNat] using endpoint (m := 197620) rounded_512 (by norm_num)
    refine ⟨h, ?_⟩
    norm_num [Printed] at h ⊢
    constructor <;> linarith only [h.1, h.2]
  · have h : Printed 6 559144 (queryLoss 1024 (ForgeryBound.lamTable 1024)) := by
      unfold queryLoss leafBudget
      rw [degOf_1024, directEps, ite_eq_right (by decide : (1024 : ℕ) ≠ 512),
        ForgeryBound.lamTable, ite_eq_right (by decide : (1024 : ℕ) ≠ 512)]
      simpa only [directGamma, FullLeaf.betaN, FullGaussian.xHat, FullGaussian.xNum, FullLeaf.delta,
        Nat.cast_ofNat] using endpoint (m := 559144) rounded_1024 (by norm_num)
    refine ⟨h, ?_⟩
    norm_num [Printed] at h ⊢
    constructor <;> linarith only [h.1, h.2]

/-- Six places in the table and three in the theorem. -/
theorem queryLoss_ceil (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    ⌈queryLoss n (ForgeryBound.lamTable n) * 10^6⌉ = (if n = 512 then 197620 else 559144 : ℤ) ∧
    ⌈queryLoss n (ForgeryBound.lamTable n) * 10^3⌉ = (if n = 512 then 198 else 560 : ℤ) := by
  obtain ⟨a, b⟩ := queryLoss_display n hn
  simpa only [apply_ite Nat.cast, Nat.cast_ofNat] using And.intro a.ceil b.ceil

end FalconQ64.Cert.FullQueryLoss
