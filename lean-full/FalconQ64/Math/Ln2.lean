/-
A rational enclosure of `ln 2` (`log_two_enclosure`, width `2^-85.34`), used by
`Cert.DirectWeight` to move the endpoint polynomial of SamplerZAC from the dyadic rate
`λ̂ ≈ ln 2 / 32` to the exact rate.

Series: `log 2 = log (1 + 1⁻¹) = Σ_k 2 / ((2k+1) 3^(2k+1))`
(Mathlib `Real.hasSum_log_one_add_inv` at `a = 1`). All terms are positive, so a partial
sum is a lower bound; the tail after `n` terms is at most `term n · 9/8` (geometric ratio
`≤ 1/9`). The enclosure uses `n = 25` terms.
-/
import FalconQ64.Spec.Degree
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import FalconQ64.Cert.ExpPoly
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace FalconQ64.Math
open FalconQ64.Spec

/-- `k`-th term of `2 artanh(1/3)`: `2 / ((2k+1) 3^(2k+1))`. -/
def ln2Term (k : ℕ) : ℚ := 2 / ((2 * k + 1) * 3 ^ (2 * k + 1))

/-- Partial sum of the first `n` terms (a lower bound for `log 2`). -/
def ln2Partial (n : ℕ) : ℚ := ((List.range n).map ln2Term).sum

/-- Tail bound after `n` terms: `Σ_{k ≥ n} term k ≤ term n · 9/8`. -/
def ln2Tail (n : ℕ) : ℚ := ln2Term n * 9 / 8

theorem ln2Partial_succ (n : ℕ) : ln2Partial (n + 1) = ln2Partial n + ln2Term n := by
  unfold ln2Partial
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

theorem ln2Partial_cast (n : ℕ) :
    (ln2Partial n : ℝ) = ∑ k ∈ Finset.range n, (ln2Term k : ℝ) := by
  induction n with
  | zero => simp [ln2Partial]
  | succ n ih => rw [ln2Partial_succ, Finset.sum_range_succ, Rat.cast_add, ih]

/-- The term of Mathlib's `Real.hasSum_log_one_add_inv` at `a = 1`. -/
theorem ln2Term_cast (k : ℕ) :
    (ln2Term k : ℝ) = 2 * (1 / (2 * (k : ℝ) + 1)) * (1 / (2 * (1 : ℝ) + 1)) ^ (2 * k + 1) := by
  unfold ln2Term
  push_cast
  rw [div_pow, one_pow]
  field_simp
  norm_num

theorem log_two_hasSum : HasSum (fun k : ℕ => (ln2Term k : ℝ)) (Real.log 2) := by
  have h := Real.hasSum_log_one_add_inv (a := (1 : ℝ)) one_pos
  convert h using 1
  · funext k
    exact ln2Term_cast k
  · norm_num

theorem ln2Term_nonneg (k : ℕ) : (0 : ℝ) ≤ ln2Term k := by
  rw [ln2Term_cast]; positivity

theorem ln2Term_tail (n i : ℕ) : (ln2Term (i + n) : ℝ) ≤ (ln2Term n : ℝ) * (1 / 9) ^ i := by
  rw [ln2Term_cast, ln2Term_cast]
  have e : (1 / (2 * (1 : ℝ) + 1)) ^ (2 * (i + n) + 1) =
      (1 / (2 * (1 : ℝ) + 1)) ^ (2 * n + 1) * (1 / 9) ^ i := by
    rw [show 2 * (i + n) + 1 = (2 * n + 1) + 2 * i by ring, pow_add, pow_mul]
    norm_num
  rw [e]
  have hle : 1 / (2 * ((i + n : ℕ) : ℝ) + 1) ≤ 1 / (2 * (n : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  have hp : 0 ≤ (1 / (2 * (1 : ℝ) + 1)) ^ (2 * n + 1) * (1 / 9 : ℝ) ^ i := by positivity
  have := mul_le_mul_of_nonneg_right hle hp
  nlinarith

/-- The series enclosure, for every number of terms. -/
theorem log_two_partial_bounds (n : ℕ) :
    (ln2Partial n : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (ln2Partial n : ℝ) + ln2Tail n := by
  have hs := log_two_hasSum
  constructor
  · rw [ln2Partial_cast]
    exact sum_le_hasSum (Finset.range n) (fun i _ => ln2Term_nonneg i) hs
  · have htail := (hasSum_nat_add_iff' n).mpr hs
    have hgeo := (hasSum_geometric_of_lt_one (r := (1 / 9 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (ln2Term n : ℝ)
    have hle := hasSum_le (fun i => ln2Term_tail n i) htail hgeo
    rw [ln2Partial_cast]
    have ht : ((ln2Tail n : ℚ) : ℝ) = (ln2Term n : ℝ) * (1 - 1 / 9)⁻¹ := by
      rw [show ((1 : ℝ) - 1 / 9)⁻¹ = 9 / 8 by norm_num]
      unfold ln2Tail
      push_cast
      ring
    rw [ht]
    linarith

/-- The rational enclosure used below: `n = 25` terms, width `2^-85.34`. -/
def ln2Lo : ℚ := ln2Partial 25

def ln2Hi : ℚ := ln2Partial 25 + ln2Tail 25

theorem log_two_enclosure : (ln2Lo : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ ln2Hi := by
  unfold ln2Lo ln2Hi
  push_cast
  exact log_two_partial_bounds 25

end FalconQ64.Math
