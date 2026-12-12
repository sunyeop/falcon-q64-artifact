/-
The discrete Gaussian on `ℤ`, its normaliser and the forty offsets `{-19, …, 20}` that contain
the support of a SamplerZAC draw (relative to `⌊c⌋`).

Paper: `construction.tex` (discrete Gaussians): `G_{σ,c}(z) = exp(-(z-c)²/(2σ²)) / Z_σ(c)`,
`Z_σ(c) = Σ_{j∈ℤ} exp(-(j-c)²/(2σ²))`; `distribution.tex` §`sec:direct-transfer` (the forty
integers `⌊c⌋ + {-19, …, 20}`).

Here the center is a real `c` and the scale parameter is the reciprocal standard deviation `v = 1/σ` (for a
stored word `V`, `v = V/2^64`). `discreteGaussian_translate` moves the center by an integer, so
statements about the offsets can be made for a center in `[0, 1)`.

No Rust function (pure math). Mathlib: `summable_geometric_of_lt_one`
(`Mathlib.Analysis.SpecificLimits.Basic`), `Summable.of_nonneg_of_le`, `sum_le_tsum`
(`Mathlib.Topology.Algebra.InfiniteSum.Real`), `Summable.of_nat_of_neg`
(`Mathlib.Topology.Algebra.InfiniteSum.NatInt`).
-/
import FalconQ64.Spec.Degree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import FalconQ64.Cert.ExpPoly
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Group.Nat.Even
import FalconQ64.Spec.Stream
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Field

namespace FalconQ64.Math

open FalconQ64.Spec

/-! ### Definitions -/

/-- Unnormalised Gaussian weight `exp(-v²(z - c)²/2)` on `ℤ` (center `c`, reciprocal standard deviation
`v = 1/σ`). -/
noncomputable def gaussWeight (c v : ℝ) (z : ℤ) : ℝ :=
  Real.exp (-(v ^ 2 * ((z : ℝ) - c) ^ 2) / 2)

/-- The normaliser `Z = Σ_{z∈ℤ} exp(-v²(z - c)²/2)` (`construction.tex`). -/
noncomputable def gaussNorm (c v : ℝ) : ℝ := ∑' z : ℤ, gaussWeight c v z

/-- The discrete Gaussian `G(z) = exp(-v²(z - c)²/2) / Z` on `ℤ`. -/
noncomputable def discreteGaussian (c v : ℝ) (z : ℤ) : ℝ := gaussWeight c v z / gaussNorm c v

/-- The forty offsets `S = {-19, …, 20}` (the integers `⌊c⌋ + S` of `distribution.tex`
§`sec:direct-transfer`, which contain every output `m, m ± 1, …, m ± 18` of SamplerZAC). -/
def offsets : Finset ℤ := Finset.Icc (-19) 20

/-! ### Basic facts -/

theorem gaussWeight_pos (c v : ℝ) (z : ℤ) : 0 < gaussWeight c v z := Real.exp_pos _

/-- The paper's `σ` form: with `v = 1/σ`, `gaussWeight = exp(-(z-c)²/(2σ²))`. -/
theorem gaussWeight_sigma (c σ : ℝ) (hσ : 0 < σ) (z : ℤ) :
    gaussWeight c (1 / σ) z = Real.exp (-((z : ℝ) - c) ^ 2 / (2 * σ ^ 2)) := by
  unfold gaussWeight
  congr 1
  field_simp

theorem gaussWeight_summable {c v : ℝ} (hv : v ≠ 0) : Summable (gaussWeight c v) := by
  have ha : 0 < v ^ 2 / 2 := by positivity
  have hr0 : 0 ≤ Real.exp (-(2 * (v ^ 2 / 2))) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(2 * (v ^ 2 / 2))) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hg := summable_geometric_of_lt_one hr0 hr1
  apply Summable.of_nat_of_neg
  · refine Summable.of_nonneg_of_le (fun n => (gaussWeight_pos c v n).le) (fun n => ?_)
      (hg.mul_left (Real.exp (v ^ 2 / 2 * (2 * c + 1))))
    simp only [gaussWeight]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.2
    push_cast
    nlinarith [mul_nonneg ha.le (sq_nonneg ((n : ℝ) - c - 1))]
  · refine Summable.of_nonneg_of_le (fun n => (gaussWeight_pos c v _).le) (fun n => ?_)
      (hg.mul_left (Real.exp (v ^ 2 / 2 * (1 - 2 * c))))
    simp only [gaussWeight]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.2
    push_cast
    nlinarith [mul_nonneg ha.le (sq_nonneg ((n : ℝ) + c - 1))]

theorem gaussNorm_pos {c v : ℝ} (hv : v ≠ 0) : 0 < gaussNorm c v :=
  (gaussWeight_summable hv).tsum_pos (fun z => (gaussWeight_pos c v z).le) 0 (gaussWeight_pos c v 0)

/-- Translation by an integer `k` (center `c + k` ↦ `c`). -/
theorem gaussWeight_translate (c v : ℝ) (k z : ℤ) :
    gaussWeight (c + k) v (z + k) = gaussWeight c v z := by
  simp only [gaussWeight]
  push_cast
  ring_nf

theorem gaussNorm_translate (c v : ℝ) (k : ℤ) : gaussNorm (c + k) v = gaussNorm c v := by
  unfold gaussNorm
  rw [← (Equiv.addRight k).tsum_eq (gaussWeight (c + k) v)]
  simp only [Equiv.coe_addRight, gaussWeight_translate]

theorem discreteGaussian_translate (c v : ℝ) (k z : ℤ) :
    discreteGaussian (c + k) v (z + k) = discreteGaussian c v z := by
  simp only [discreteGaussian, gaussWeight_translate, gaussNorm_translate]

theorem discreteGaussian_pos {c v : ℝ} (hv : v ≠ 0) (z : ℤ) : 0 < discreteGaussian c v z :=
  div_pos (gaussWeight_pos c v z) (gaussNorm_pos hv)

theorem discreteGaussian_summable {c v : ℝ} (hv : v ≠ 0) : Summable (discreteGaussian c v) :=
  (gaussWeight_summable hv).div_const _

theorem discreteGaussian_tsum {c v : ℝ} (hv : v ≠ 0) : ∑' z, discreteGaussian c v z = 1 := by
  simp only [discreteGaussian]
  rw [tsum_div_const]
  exact div_self (gaussNorm_pos hv).ne'

theorem sum_discreteGaussian_le_one {c v : ℝ} (hv : v ≠ 0) (S : Finset ℤ) :
    ∑ z ∈ S, discreteGaussian c v z ≤ 1 :=
  ((discreteGaussian_summable hv).sum_le_tsum S
    (fun z _ => (discreteGaussian_pos hv z).le)).trans_eq (discreteGaussian_tsum hv)

end FalconQ64.Math
