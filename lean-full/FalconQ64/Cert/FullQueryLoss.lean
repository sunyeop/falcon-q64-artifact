/-
Current degree parameters connected to the real-valued certificate in
FullQueryNumbers. This file uses the intermediate Gaussian on ℤ and the
full-paper sampler orders, independently of the preliminary certificate.
-/
import FalconQ64.Cert.FullQueryNumbers
import FalconQ64.Math.FullTransferBounds
import FalconQ64.Math.CandidateNumbers

set_option autoImplicit false

namespace FalconQ64.Cert.FullQueryLoss

open FalconQ64.Spec.DirectSigner (directGamma directEps)
open FalconQ64.Math
open FalconQ64.Math.CandidateDist (degOf degOf_512 degOf_1024)

/-- Total divergence budget of the sampler at a single target in nats. -/
noncomputable def leafBudget (n : ℕ) : ℝ := 2 * (n : ℝ) * FullLeaf.delta (degOf n)

/-- Combined specification loss for the window, in bits. -/
noncomputable def queryLoss (n : ℕ) (lam : ℝ) : ℝ :=
  loss (directGamma (degOf n)) (FullLeaf.betaN (degOf n)) lam
    (FullGaussian.xHat (degOf n)) (leafBudget n) (directEps n)

theorem leafBudget_nonneg (n : ℕ) : 0 ≤ leafBudget n :=
  mul_nonneg (by positivity) (FullTransfer.delta_nonneg _)

theorem eps_nonneg (n : ℕ) : 0 ≤ directEps n := by
  unfold directEps; split <;> positivity

theorem queryLoss_mono (n : ℕ) {lam lam' : ℝ} (h : lam ≤ lam') :
    queryLoss n lam ≤ queryLoss n lam' :=
  loss_mono (FullTransfer.gamma_gt _) (FullTransfer.beta_gt _) (eps_nonneg n) h

theorem query_loss_512_sharp : queryLoss 512 128 < 0.197620 := by
  unfold queryLoss leafBudget
  rw [degOf_512, directEps, ite_eq_left rfl]
  simpa only [directGamma, FullLeaf.betaN, FullGaussian.xHat, FullGaussian.xNum, FullLeaf.delta,
    Nat.cast_ofNat] using row_512.2.2.2.2.2.2

theorem query_loss_1024_sharp : queryLoss 1024 256 < 0.559144 := by
  unfold queryLoss leafBudget
  rw [degOf_1024, directEps, ite_eq_right (by decide : (1024 : ℕ) ≠ 512)]
  simpa only [directGamma, FullLeaf.betaN, FullGaussian.xHat, FullGaussian.xNum, FullLeaf.delta,
    Nat.cast_ofNat] using row_1024.2.2.2.2.2.2

/-- Uniform over the specified ideal security levels, leaving a rounding
margin for disagreement with the actual traversal in the Rust theorem. -/
theorem query_loss_le (n : ℕ) (hn : n = 512 ∨ n = 1024) (lam : ℝ)
    (hlam : lam ≤ ForgeryBound.lamTable n) :
    queryLoss n lam ≤ lossLimit n - 1/8192 := by
  refine (queryLoss_mono n hlam).trans ?_
  rcases hn with rfl | rfl
  · rw [ForgeryBound.lamTable, ite_eq_left rfl]
    exact query_loss_512_sharp.le.trans (by norm_num [lossLimit])
  · rw [ForgeryBound.lamTable, ite_eq_right (by decide : (1024 : ℕ) ≠ 512)]
    exact query_loss_1024_sharp.le.trans (by norm_num [lossLimit])

end FalconQ64.Cert.FullQueryLoss
