/-
Two-sided enclosure of A_n in the uniform-target calculation.  Both
sides use the normalizer sqrt(2π) s (1+δθ).  These are endpoints
for the subprobability used in the proof, not for the actual mass
of the ideal law.
-/
import FalconQ64.Math.FullUniformInteger

set_option autoImplicit false

namespace FalconQ64.Math.FullUniform.Display

open FalconQ64.Spec (Degree)
open FalconQ64.Spec.Output (degreeN)
open FalconQ64.Cert.ProductGrid
open FalconQ64.Math.GateNumbers (sLo sigmaSig_bounds sigmaSig_range degreeN_eq rate_bounds)

def upperAtom (d : Degree) (k : ℕ) : ℕ :=
  upperMul scaleN (factLo d + 10) (qpow (upperMul scaleN) scaleN 20 (k * k) (rateHi d))

theorem factor_upper (d : Degree) :
    1 / ZUpper (sigmaSig (degreeN d)) ≤ ((factLo d + 10 : ℕ) : ℝ) / scaleN := by
  have hs : 0 < sigmaSig (degreeN d) := by linarith [(sigmaSig_range d).1]
  have hd : 0 < deltaTheta := by norm_num [deltaTheta, poissonQ0]
  have hπ : (2.5066282746310005023 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    apply (Real.le_sqrt (by norm_num) (by positivity : (0 : ℝ) ≤ 2 * Real.pi)).2
    linarith only [Real.pi_gt_d20]
  have hlo : (1 + deltaTheta) * (2.5066282746310005023 * (sLo d : ℝ)) ≤
      ZUpper (sigmaSig (degreeN d)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sigmaSig_bounds d).1 (by norm_num :
      (0 : ℝ) ≤ 2.5066282746310005023) |>.trans
        (mul_le_mul_of_nonneg_right hπ hs.le)) (by positivity)
  rw [div_le_div_iff₀ (upper_pos hs) (show (0 : ℝ) < scaleN by norm_num [scaleN])]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlo (by positivity))
  cases d <;> norm_num [deltaTheta, poissonQ0, factLo, sLo, scaleN]

theorem atom_upper (d : Degree) (z : ℤ) (hz : z.natAbs ≤ 840) :
    atomWeight (sigmaSig (degreeN d)) z ≤ (upperAtom d z.natAbs : ℝ) / scaleN := by
  have size : z.natAbs * z.natAbs < 2^20 :=
    lt_of_le_of_lt (Nat.mul_le_mul hz hz) (by decide)
  have up : scaleN ≠ 0 := by decide
  have hi := qpow_upper _ up 20 _ size _ _ (Real.exp_pos _).le (rate_bounds d).2
  have he : atomWeight (sigmaSig (degreeN d)) z =
      (1 / ZUpper (sigmaSig (degreeN d))) *
      Real.exp (-1 / (2 * sigmaSig (degreeN d) ^ 2)) ^ (z.natAbs * z.natAbs) := by
    unfold atomWeight
    rw [← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs, ← pow_two, sq_abs,
      ← mul_div_assoc, mul_neg_one, mul_comm (1 / _), ← div_eq_mul_one_div]
  rw [he]
  exact (mul_le_mul (factor_upper d) hi (by positivity) (by positivity)).trans
    (rounded_upper _ _ _ up)

/-- Integer upper buckets checked against all 1681 atom weights. -/
def upperBuckets : Degree → List ℕ
  | .n512 => [5582812311530774210995, 3185491441320839439486, 1024972849787038037934,
      186451978095898445526, 19130744081986836114, 1104258153187696560, 32466100837897030]
  | .n1024 => [5510570047153134285191, 3197586251609375883576, 1064264240373683573432,
      203734138484523108962, 22385280970944535974, 1408377954502389820, 45670331739482858]

theorem buckets_eq (d : Degree) :
    (List.range 7).map (fun j => bucketN (upperAtom d) j 1681) = upperBuckets d := by
  cases d <;> decide +kernel

theorem buckets_sum (d : Degree) :
    (∑ i : Fin 1681, upperAtom d (atom i).natAbs) = (upperBuckets d).sum := by
  have h := bucket_weighted (upperAtom d) 1 1681 le_rfl
  simp only [one_pow, mul_one] at h
  rw [← buckets_eq, sum_seven, h]
  simp_rw [atom_natAbs]
  exact Fin.sum_univ_eq_sum_range (fun i => upperAtom d (atomAbs i)) 1681

def upperCount (d : Degree) : ℕ :=
  let n := 2 ^ logN d
  (upperBuckets d).sum ^ n * (prefixReversed (upperBuckets d) n (boundDigit d)).sum

theorem upperCount_eq (d : Degree) :
    upperCount d = passSum (2 ^ logN d) (boundDigit d) (fun z => upperAtom d z.natAbs) := by
  have hs := (prefixReversed_correct (weightPolynomial (upperAtom d)) (upperBuckets d)
    (2 ^ logN d) (boundDigit d) (by cases d <;> decide)
    (weightPolynomial_coeff _ _ (buckets_eq d)) (weightPolynomial_cutoff _)
    (by cases d <;> decide)).2
  change (prefixReversed (upperBuckets d) (2 ^ logN d) (boundDigit d)).sum =
    low (boundDigit d) (weightPolynomial (upperAtom d) ^ 2 ^ logN d) at hs
  unfold upperCount passSum
  dsimp only
  rw [hs, buckets_sum, weightPolynomial, word_power, low_pmf]
  simp only [listScore, GateNumbers.digits_eq]

def massLo : Degree → ℕ | .n512 => 99959531841627 | .n1024 => 99782728407448
def massHi : Degree → ℕ | .n512 => 99959531841629 | .n1024 => 99782728407451

theorem count_bounds (d : Degree) :
    massLo d * scaleN ^ (2 * 2 ^ logN d) ≤ derivativeCount d * 10^14 ∧
      upperCount d * 10^14 ≤ massHi d * scaleN ^ (2 * 2 ^ logN d) := by
  cases d <;> decide +kernel

theorem mass_bounds (d : Degree) :
    (massLo d : ℝ) / 10^14 ≤ A d (sigmaSig (degreeN d)) ∧
      A d (sigmaSig (degreeN d)) ≤ (massHi d : ℝ) / 10^14 := by
  have hn : 0 < sigmaSig (degreeN d) := by linarith [(sigmaSig_range d).1]
  have h1 := passSum_scaled_lower d (atomWeight (sigmaSig (degreeN d))) (atom_lower d)
  have h2 := passSum_mono (2 ^ logN d) (boundDigit d) (atomWeight (sigmaSig (degreeN d)))
    (fun z => (upperAtom d z.natAbs : ℝ) / scaleN)
    (fun z => (atomWeight_pos hn z).le) (atom_upper d)
  rw [← derivativeCount_passSum] at h1
  rw [passSum_scaled _ _ (fun z => upperAtom d z.natAbs), ← upperCount_eq] at h2
  rw [A_eq_passSum, degreeN_eq d]
  rw [degreeN_eq d] at h1 h2
  have hp : (0 : ℝ) < scaleN := by norm_num [scaleN]
  constructor
  · refine le_trans ?_ h1
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    exact_mod_cast (count_bounds d).1
  · refine h2.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (count_bounds d).2

end FalconQ64.Math.FullUniform.Display
