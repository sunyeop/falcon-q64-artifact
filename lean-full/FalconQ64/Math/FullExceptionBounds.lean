/-
Appendix F.1. Certificate for the union of the 2n signature-coordinate
tails and 2n projections for the sampled integers. The displayed
two-decimal exponents bound this expression, not the actual probability
from below.
-/
import FalconQ64.Math.GateNumbers
import FalconQ64.Math.IdealDensity

set_option autoImplicit false

namespace FalconQ64.Math.IntegerReference

/-- Squared norm bound of the functionals `X ↦ z_k − b_k` (`IdealGeometry.sigPointR_inverse`:
`‖u_k‖² = (‖F‖²+‖G‖²)/q²` or `(‖f‖²+‖g‖²)/q²`, both `≤ 2n·127²/q²` under `KeyCond`). -/
noncomputable def zFunctionalNorm (n : ℕ) : ℝ := 2 * n * 127 ^ 2 / 12289 ^ 2

/-- The union of the `4n` Chernoff tails (`IdealDensity.distP_tail` for the `2n` functionals of `z`,
`distP_coord_tail` for the `2n` coordinates of `X`; `|b_k| ≤ 1/2`, so `|z_k| ≥ 18433` forces
`|z_k − b_k| ≥ 18433 − 1/2`):
`2n · 2ρ e^{−(18433−1/2)²/(2s²r)} + 2n · 2ρ e^{−6145²/(2s²)}`, `ρ = mgfFactor n`. -/
noncomputable def epsExpr (n : ℕ) (s : ℝ) : ℝ :=
  2 * n * (2 * IdealDensity.mgfFactor n *
      Real.exp (-((36865 / 2 : ℝ) ^ 2) / (2 * s ^ 2 * zFunctionalNorm n))) +
    2 * n * (2 * IdealDensity.mgfFactor n * Real.exp (-((6145 : ℝ) ^ 2) / (2 * s ^ 2)))

end FalconQ64.Math.IntegerReference

namespace FalconQ64.Math.FullGaussian

open FalconQ64.Spec (Degree)
open FalconQ64.Spec.Output (degreeN)
open FalconQ64.Math.GateEvents (epsTable)
open FalconQ64.Math.GateNumbers (sigmaSig_bounds sigmaSig_range sLo sHi cPlus_le
  cPlusHi one_le_cPlus)
open FalconQ64.Math.IntegerReference (epsExpr zFunctionalNorm)
open FalconQ64.Math.IdealDensity (mgfFactor)
noncomputable section

/-- H = 6145²/(2 σ_sig²) in the appendix. -/
def height (n : ℕ) : ℝ := (6145 : ℝ)^2 / (2 * sigmaSig n ^ 2)

/-- The displayed upper bound for the union of both kinds of exceptional path. -/
def exceptionBound (n : ℕ) : ℝ :=
  4 * n * mgfFactor n * (Real.exp (-height n) + Real.exp (-25 * height n))

/-- Exponents for the two rows of the published check. -/
def exceptionExponent (n : ℕ) : ℝ := if n = 512 then 98063/100 else 94864/100

private def scale (n : ℕ) : ℝ := if n = 512 then 11 else 12

private theorem height_bounds (d : Degree) :
    let n := degreeN d
    600 ≤ height n ∧
      (exceptionExponent n + scale n) * Real.log 2 + 1/2^10 < height n ∧
      height n < (exceptionExponent n + scale n + 1/100) * Real.log 2 := by
  intro n
  obtain ⟨hlo,hhi⟩ := sigmaSig_bounds d
  have hs : 0 < sigmaSig n := lt_of_lt_of_le (by norm_num) (sigmaSig_range d).1
  have hl : 0 < (sLo d : ℝ) := by cases d <;> norm_num [sLo]
  have low : (6145:ℝ)^2 / (2 * (sHi d : ℝ)^2) ≤ height n := by
    unfold height
    gcongr
  have high : height n ≤ (6145:ℝ)^2 / (2 * (sLo d : ℝ)^2) := by
    unfold height
    gcongr
  have l := Real.log_two_gt_d9
  have h := Real.log_two_lt_d9
  dsimp only [n] at low high ⊢
  cases d <;> norm_num [degreeN, scale, exceptionExponent, sLo, sHi] at low high ⊢ <;>
    refine ⟨?_,?_,?_⟩ <;> linarith only [low,high,l,h]

private theorem scale_exp (d : Degree) :
    4 * (degreeN d : ℝ) = Real.exp (scale (degreeN d) * Real.log 2) := by
  rw [mul_comm _ (Real.log 2), ← Real.rpow_def_of_pos (by norm_num)]
  cases d <;> norm_num [degreeN, scale]

private theorem small_factor (d : Degree) :
    let n := degreeN d
    mgfFactor n * (1 + Real.exp (-24 * height n)) ≤ Real.exp (1/2^10) := by
  intro n
  have hmass : mgfFactor n ≤ 1 + 1/2^29 :=
    (cPlus_le d).trans (by norm_num [cPlusHi])
  have htail : Real.exp (-24 * height n) ≤ 1/2^13 := by
    rw [neg_mul, Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ((le_trans ?_ (Real.add_one_le_exp _)))
    linarith only [(height_bounds d).1]
  exact (mul_le_mul hmass (add_le_add le_rfl htail) (by positivity) (by positivity)).trans
    ((by norm_num : (1 + 1/(2:ℝ)^29) * (1 + 1/2^13) ≤ 1/2^10 + 1).trans
      (Real.add_one_le_exp _))

private theorem height_factor (d : Degree) :
    let n := degreeN d
    exceptionBound n = mgfFactor n * (1 + Real.exp (-24 * height n)) *
      Real.exp (scale n * Real.log 2 - height n) := by
  intro n
  have e : Real.exp (-25 * height n) = Real.exp (-height n) * Real.exp (-24 * height n) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold exceptionBound
  rw [e, scale_exp d, sub_eq_add_neg, Real.exp_add]
  ring

/-- Norm of the inverse-basis column majorant and the required
projection in Appendix F.1. The half-unit is the bound on |bᵢ|. -/
theorem projection_threshold (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    Real.sqrt (zFunctionalNorm n) = 127 * Real.sqrt (2 * n) / 12289 ∧
    Real.sqrt (zFunctionalNorm n) < 1 / 2 ∧
    (5 : ℝ) * 6145 < 2 * 18433 - 1 ∧
    25 * (6145:ℝ)^2 * zFunctionalNorm n ≤ (36865/2)^2 := by
  have hm : 0 ≤ zFunctionalNorm n := by unfold zFunctionalNorm; positivity
  have hr : Real.sqrt (zFunctionalNorm n) < 1 / 2 := by
    apply (Real.sqrt_lt hm (by norm_num)).mpr
    rcases hn with rfl | rfl <;> norm_num [zFunctionalNorm]
  have hc : (5 : ℝ) * 6145 < 2 * 18433 - 1 := by norm_num
  refine ⟨?_, hr, hc, ?_⟩
  · rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity), Real.sq_sqrt hm,
      div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    unfold zFunctionalNorm
    ring
  · have h : 5 * 6145 * Real.sqrt (zFunctionalNorm n) ≤ 36865/2 := by
      linarith only [hr, hc]
    have hh := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow, Real.sq_sqrt hm] at hh
    linarith only [hh]

/-- The exact union bound on the ideal path law is no greater than the
expression in the paper. The factor 25 comes from the projection needed
for an integer coordinate to reach magnitude 18433. -/
theorem projected_exception (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    epsExpr n (sigmaSig n) ≤ exceptionBound n := by
  obtain ⟨d, rfl⟩ : ∃ d, degreeN d = n := by
    rcases hn with rfl | rfl
    · exact ⟨.n512, rfl⟩
    · exact ⟨.n1024, rfl⟩
  let n := degreeN d
  have hs : 0 < sigmaSig n := lt_of_lt_of_le (by norm_num) (sigmaSig_range d).1
  have hn' : 0 < zFunctionalNorm n := by cases d <;> norm_num [n,zFunctionalNorm,degreeN]
  have hx := (projection_threshold n hn).2.2.2
  have hz : -((36865/2:ℝ)^2) / (2 * sigmaSig n ^ 2 * zFunctionalNorm n) ≤ -25 * height n := by
    rw [neg_div, neg_mul, neg_le_neg_iff, height, ← mul_div_assoc]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ 2 * sigmaSig n ^ 2 by positivity)]
  have hm : 0 ≤ mgfFactor n := zero_le_one.trans (one_le_cPlus n)
  have hz' := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz)
    (show 0 ≤ 4 * (n:ℝ) * mgfFactor n by positivity)
  unfold epsExpr exceptionBound
  rw [neg_div _ ((6145:ℝ)^2)]
  change 2 * (n:ℝ) * (2 * mgfFactor n *
      Real.exp (-((36865/2:ℝ)^2) / (2 * sigmaSig n ^ 2 * zFunctionalNorm n))) +
    2 * n * (2 * mgfFactor n * Real.exp (-height n)) ≤
      4 * n * mgfFactor n * (Real.exp (-height n) + Real.exp (-25 * height n))
  linarith only [hz']

private theorem lower_exponent (d : Degree) :
    let n := degreeN d
    (2:ℝ)^(-(exceptionExponent n + 1/100)) < epsExpr n (sigmaSig n) := by
  intro n
  have hm : 1 ≤ mgfFactor n := one_le_cPlus n
  have hm0 : 0 ≤ mgfFactor n := zero_le_one.trans hm
  calc
    _ < Real.exp (scale n * Real.log 2 - height n) := by
      rw [Real.rpow_def_of_pos (by norm_num), Real.exp_lt_exp]
      linarith only [(height_bounds d).2.2]
    _ = 4 * n * Real.exp (-height n) := by
      rw [sub_eq_add_neg, Real.exp_add, scale_exp d]
    _ ≤ 2 * n * (2 * mgfFactor n * Real.exp (-height n)) := by
      linarith only [mul_le_mul_of_nonneg_right hm
        (show 0 ≤ 4 * (n:ℝ) * Real.exp (-height n) by positivity)]
    _ ≤ epsExpr n (sigmaSig n) := by
      unfold epsExpr
      rw [neg_div _ ((6145:ℝ)^2)]
      exact le_add_of_nonneg_left (by positivity)

/-- The published two-decimal exponents enclose both analytic expressions.
In particular 948.65 would overstate the exponent at degree 1024. -/
theorem exception_rounding (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    (2:ℝ)^(-(exceptionExponent n + 1/100)) < epsExpr n (sigmaSig n) ∧
    epsExpr n (sigmaSig n) ≤ exceptionBound n ∧
    exceptionBound n < (2:ℝ)^(-exceptionExponent n) ∧
    (2:ℝ)^(-exceptionExponent n) < epsTable n := by
  refine ⟨?_, projected_exception n hn, ?_, ?_⟩
  · rcases hn with rfl | rfl
    · exact lower_exponent .n512
    · exact lower_exponent .n1024
  · obtain ⟨d,rfl⟩ : ∃ d, degreeN d = n := by
      rcases hn with rfl | rfl
      · exact ⟨.n512,rfl⟩
      · exact ⟨.n1024,rfl⟩
    rw [height_factor d]
    refine (mul_le_mul_of_nonneg_right (small_factor d) (Real.exp_pos _).le).trans_lt ?_
    rw [← Real.exp_add, Real.rpow_def_of_pos (by norm_num), Real.exp_lt_exp]
    linarith only [(height_bounds d).2.1]
  · unfold epsTable exceptionExponent
    split <;> exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)

end
end FalconQ64.Math.FullGaussian
