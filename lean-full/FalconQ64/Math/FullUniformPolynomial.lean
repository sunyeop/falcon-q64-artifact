/-
Uniform hashed target, b4413e1. The atom polynomial P groups the 1681
capped integers by their extra bit count. The exact expression A includes
all words in the first block and the low K_n coefficients in the second.
-/
import FalconQ64.Math.FullUniformPacked
import FalconQ64.Math.FullUniformMass
import Mathlib.Algebra.Polynomial.Derivative

set_option autoImplicit false

noncomputable section

namespace FalconQ64.Math.FullUniform

open Polynomial
open FalconQ64.Spec (Degree)
open FalconQ64.Spec.Output (degreeN Kn)
open FalconQ64.Cert.ProductGrid
open FalconQ64.Math.GateNumbers (sHi sigmaSig_bounds sigmaSig_range rate_bounds degreeN_eq)

/-- p_j in the full version. -/
def bucket (s : ℝ) (j : ℕ) : ℝ :=
  ∑ i : Fin 1681 with (atom i).natAbs / 128 = j, atomWeight s (atom i)

def P (s : ℝ) : ℝ[X] := atomPoly (atomWeight s) (fun z => z.natAbs / 128)

theorem P_coeff (s : ℝ) (j : ℕ) : (P s).coeff j = bucket s j := by
  simp [P, atomPoly, finsetSum_coeff, coeff_monomial, bucket, Finset.sum_filter]

theorem bucket_zero (s : ℝ) (j : ℕ) (hj : 7 ≤ j) : bucket s j = 0 := by
  rw [bucket, Finset.sum_filter]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hb := atom_capped i
  rw [ite_eq_right (by omega : (atom i).natAbs / 128 ≠ j)]

theorem P_buckets (s : ℝ) :
    P s = ∑ j ∈ Finset.range 7, monomial j (bucket s j) := by
  ext j
  rw [P_coeff, finsetSum_coeff]
  by_cases hj : j < 7
  · simp [coeff_monomial, hj]
  · simp [coeff_monomial, hj, bucket_zero s j (by omega)]

theorem P_one (s : ℝ) : (P s).eval 1 = ∑ i : Fin 1681, atomWeight s (atom i) := by
  simp [P, atomPoly, eval_finsetSum, eval_monomial]

/-- Derivative identity shared by the real mass polynomial and its
integer lower approximation. -/
theorem power_derivative_identity {R : Type} [CommSemiring R] (p : R[X]) (n : ℕ) :
    p * derivative (p ^ n) = C (n : R) * derivative p * (p ^ n) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_pow_succ, pow_succ, Nat.cast_succ]
    ring

/-- Differential identity used to check the coefficients in the manuscript. -/
theorem P_derivative (s : ℝ) (n : ℕ) :
    P s * derivative (P s ^ n) = C (n : ℝ) * derivative (P s) * (P s ^ n) :=
  power_derivative_identity _ _

/-- A_n, before the norm test. -/
def A (d : Degree) (s : ℝ) :=
  (P s).eval 1 ^ degreeN d * ∑ k ∈ Finset.range (Kn d), (P s ^ degreeN d).coeff k

theorem Kn_eq (d : Degree) : Kn d = boundDigit d + 1 := by cases d <;> rfl

theorem A_eq_passSum (d : Degree) (s : ℝ) :
    A d s = passSum (degreeN d) (boundDigit d) (atomWeight s) := by
  rw [A, P_one, Kn_eq, passSum]
  congr 1
  change low (boundDigit d) ((atomPoly (atomWeight s) (fun z => z.natAbs / 128)) ^
    degreeN d) = _
  rw [word_power, low_pmf]
  simp only [listScore, GateNumbers.digits_eq]

/-- Rounded lower reciprocal of the *upper* normalizer. -/
theorem factor_lower (d : Degree) :
    (factLo d : ℝ) / scaleN ≤ 1 / ZUpper (sigmaSig (degreeN d)) := by
  have hs : 0 < sigmaSig (degreeN d) := by linarith [(sigmaSig_range d).1]
  have hd : 0 < deltaTheta := by norm_num [deltaTheta, poissonQ0]
  have hπ : Real.sqrt (2 * Real.pi) ≤ 2.5066282746310005025 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num, by linarith only [Real.pi_lt_d20]⟩
  have hhi : ZUpper (sigmaSig (degreeN d)) ≤
      (1 + deltaTheta) * (2.5066282746310005025 * (sHi d : ℝ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hπ (sigmaSig_bounds d).2 hs.le (by norm_num))
      (by positivity)
  rw [div_le_div_iff₀ (show (0 : ℝ) < scaleN by norm_num [scaleN]) (upper_pos hs), one_mul]
  refine le_trans (mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg _)) ?_
  cases d <;> norm_num [deltaTheta, poissonQ0, factLo, sHi, scaleN]

theorem atom_lower (d : Degree) (z : ℤ) (hz : z.natAbs ≤ 840) :
    (atomLoN d z.natAbs : ℝ) / scaleN ≤ atomWeight (sigmaSig (degreeN d)) z := by
  have size : z.natAbs * z.natAbs < 2^20 :=
    lt_of_le_of_lt (Nat.mul_le_mul hz hz) (by decide)
  have up : scaleN ≠ 0 := by decide
  have lo := qpow_lower _ up 20 _ size _ _ (rate_bounds d).1
  have hf := factor_lower d
  have hf0 : (0 : ℝ) ≤ (factLo d : ℝ) / scaleN := by positivity
  have he : atomWeight (sigmaSig (degreeN d)) z =
      (1 / ZUpper (sigmaSig (degreeN d))) *
      Real.exp (-1 / (2 * sigmaSig (degreeN d) ^ 2)) ^ (z.natAbs * z.natAbs) := by
    unfold atomWeight
    rw [← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs, ← pow_two, sq_abs,
      ← mul_div_assoc, mul_neg_one, mul_comm (1 / _), ← div_eq_mul_one_div]
  rw [he]
  exact (rounded_lower _ _ _ up).trans
    (mul_le_mul hf lo (by positivity) (hf0.trans hf))

/-- The entire acceptance polynomial is rounded down. Only the integer
lower weights participate in the packed certificate. -/
theorem A_lower (d : Degree) :
    (floorNum d : ℝ) / 10^8 ≤ A d (sigmaSig (degreeN d)) := by
  rw [A_eq_passSum, degreeN_eq d]
  simpa only [degreeN_eq] using
    passSum_lower d (atomWeight (sigmaSig (degreeN d))) (atom_lower d)

end FalconQ64.Math.FullUniform
