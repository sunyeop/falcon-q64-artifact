/-
Numerical inequalities used in Proposition 3 and its appendix, with the
full paper's orders and the outward-rounded tree divergence in nats.
-/
import FalconQ64.Math.FullTransferBounds
import FalconQ64.Math.ExpEnclosure
import FalconQ64.Math.CandidateNumbers
import FalconQ64.Math.GateEvents

set_option autoImplicit false
set_option exponentiation.threshold 2048

namespace FalconQ64.Math.FullRetry

open FalconQ64.Spec
open FalconQ64.Spec.DirectSigner (directGamma)
open FalconQ64.Math.CandidateDist (degOf degOf_512 degOf_1024)
open FalconQ64.Math.GateEvents (epsTable)
open FalconQ64.Math.FullGaussian (xHat xNum)
open FalconQ64.Math.FullLeaf (betaN delta)

/-- Total variation allowance d_n, including integer reconstruction. -/
noncomputable def tvLimit (n : ℕ) : ℝ :=
  Real.sqrt (n * delta (degOf n)) + Real.sqrt (xHat (degOf n) / 2) + epsTable n

theorem tvLimit_nonneg (n : ℕ) : 0 ≤ tvLimit n := by
  unfold tvLimit epsTable
  split <;> positivity

/- At scale 2^34 the first square root is either 3/4 or 1. Enclose
the second one by consecutive multiples of 1/10^9. -/
def leafPart (n : ℕ) : ℚ := if n = 512 then 3 / 4 else 1
def treeLo (n : ℕ) : ℚ :=
  if n = 512 then 358426376 / 10^9 else 935049287 / 10^9

theorem tv_scaled (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    ((leafPart n + treeLo n : ℚ) : ℝ) ≤ 2^34 * tvLimit n ∧
    2^34 * tvLimit n ≤ ((leafPart n + treeLo n + 2/10^9 : ℚ) : ℝ) := by
  have ha : Real.sqrt (n * delta (degOf n)) = (leafPart n : ℝ) / 2^34 := by
    apply le_antisymm
    · apply Real.sqrt_le_iff.mpr
      rcases hn with rfl | rfl <;> norm_num [degOf_512, degOf_1024, leafPart, delta]
    · apply Real.le_sqrt_of_sq_le
      rcases hn with rfl | rfl <;> norm_num [degOf_512, degOf_1024, leafPart, delta]
  have hl : (treeLo n : ℝ) / 2^34 ≤ Real.sqrt (xHat (degOf n) / 2) := by
    apply Real.le_sqrt_of_sq_le
    rcases hn with rfl | rfl <;> norm_num [treeLo, degOf_512, degOf_1024, xHat, xNum]
  have hh : Real.sqrt (xHat (degOf n) / 2) ≤ ((treeLo n : ℝ) + 1 / 10^9) / 2^34 := by
    apply Real.sqrt_le_iff.mpr
    rcases hn with rfl | rfl <;> norm_num [treeLo, degOf_512, degOf_1024, xHat, xNum]
  have he : 0 ≤ epsTable n ∧ epsTable n ≤ (1 / 10^9) / 2^34 := by
    unfold epsTable
    split <;> norm_num
  unfold tvLimit
  rw [ha]
  push_cast
  constructor <;> linarith only [hl, hh, he.1, he.2]

/-- The five places of the exponent printed for the TV allowance by
`check80.py`. This is the exponent of the analytical bound. -/
def tvBits (n : ℕ) : ℚ := if n = 512 then 3385148 / 10^5 else 3304762 / 10^5

theorem tvLimit_display (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    (2:ℝ)^(-((tvBits n : ℝ) + 1/10^5)) < tvLimit n ∧
      tvLimit n < (2:ℝ)^(-(tvBits n : ℝ)) := by
  have h := ExpEnclosure.scaled_interval 34 (34 - tvBits n - 1/10^5) (34 - tvBits n)
    (leafPart n + treeLo n) (leafPart n + treeLo n + 2/10^9)
    (by rcases hn with rfl | rfl <;> decide +kernel)
    (by rcases hn with rfl | rfl <;> decide +kernel)
    (by rcases hn with rfl | rfl <;> decide +kernel)
    (by rcases hn with rfl | rfl <;> decide +kernel) (tv_scaled n hn)
  push_cast at h
  rw [show (34:ℝ) - tvBits n - 1/10^5 - 34 = -((tvBits n : ℝ) + 1/10^5) by ring,
      show (34:ℝ) - tvBits n - 34 = -(tvBits n : ℝ) by ring] at h
  exact h

theorem tvLimit_lt (n : ℕ) (hn : n = 512 ∨ n = 1024) : tvLimit n < 1 / 2^33 := by
  refine (tvLimit_display n hn).2.trans ?_
  rw [show (1:ℝ) / 2^33 = (2:ℝ)^(-(33:ℝ)) by norm_num]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    (by rcases hn with rfl | rfl <;> norm_num [tvBits])

/-- Conditions on the sampler divergence for the TV and event comparisons. -/
theorem sampler_limits (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    2 ≤ (betaN (degOf n) : ℝ) ∧ 0 < (n : ℝ) * delta (degOf n) ∧
    ((betaN (degOf n) : ℝ)-1) * (2 * ((n : ℝ) * delta (degOf n))) ≤ 1 / 2 ∧
    2 * (n : ℝ) * delta (degOf n) ≤ 1 / 2000 := by
  rcases hn with rfl | rfl <;> norm_num [degOf_512, degOf_1024, delta, betaN]

/-- Conditions on the tree divergence for the TV and event comparisons. -/
theorem tree_limits (dg : Degree) :
    2 ≤ (directGamma dg : ℝ) ∧ 0 < xHat dg / 2 ∧
    ((directGamma dg : ℝ)-1) * (2 * (xHat dg / 2)) ≤ 1 / 2 ∧
    xHat dg ≤ 1 / 2000 := by
  cases dg <;> norm_num [directGamma, xHat, xNum]

/-- Exponents for the two event transfers, rounded down to leave room
for disagreement between the translated and mathematical observations. -/
theorem arithmetic_exponents (dg : Degree) :
    86947 / 100 ≤ (870 - 1/1000) * (1 - 1/(directGamma dg : ℝ)) ∧
    8691 / 10 ≤ (86947 / 100 - 1/1000) * (1 - 1/(betaN dg : ℝ)) := by
  cases dg <;> norm_num [directGamma, betaN]

theorem irregular_exponents (dg : Degree) :
    1785 ≤ (1788 - 1/1000) * (1 - 1/(directGamma dg : ℝ)) ∧
    1783 ≤ (1785 - 1/1000) * (1 - 1/(betaN dg : ℝ)) := by
  cases dg <;> norm_num [directGamma, betaN]

/-- First-attempt bounds as probabilities. -/
noncomputable def firstLimit (n : ℕ) : ℝ := if n = 512 then 47/100000 else 219/100000

theorem firstLimit_le (n : ℕ) : firstLimit n ≤ 11 / 5000 := by
  unfold firstLimit
  split <;> norm_num

/-- The two extra TV allowances cover the ideal and the translated
signer separately. The shortage term concerns only the 4n-byte test. -/
theorem first_margin (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    (if n = 512 then 454 / 1000000 else 2173 / 1000000) + 1 / 2^33 + 1 / 2^(2*n) +
      1 / 2^16 + 1 / 2^33 < firstLimit n := by
  have hshort : 1 / (2 : ℝ)^(2*n) ≤ 1 / 2^33 :=
    one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega))
  unfold firstLimit
  split <;> linarith only [hshort]

end FalconQ64.Math.FullRetry
