/-
Integer evaluation of the coefficient recurrence. At step k, list entry
j − 1 is c_(k−j), with the newest coefficient first. The last indices
are 392 for n = 512 and 696 for n = 1024. Thus k ≤ n, so (n + 1)j − k
is nonnegative for every j ≥ 1 used by the recurrence.
-/
import FalconQ64.Math.FullUniformRecurrence

set_option autoImplicit false

namespace FalconQ64.Math.FullUniform

open Polynomial
open FalconQ64.Spec (Degree)
open FalconQ64.Cert.ProductGrid

def numerator (p : List ℕ) (n k : ℕ) (cs : List ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => numerator p n k cs i +
      ((n+1)*(i+1)-k) * p.getD (i+1) 0 * cs.getD i 0

def prefixReversed (p : List ℕ) (n : ℕ) : ℕ → List ℕ
  | 0 => [(p.getD 0 0)^n]
  | k + 1 =>
    let cs := prefixReversed p n k
    (numerator p n (k+1) cs (min (k+1) 6) / ((k+1) * p.getD 0 0)) :: cs

def derivativeCount (d : Degree) : ℕ :=
  let n := 2 ^ logN d
  total d false ^ n * (prefixReversed (buckets d false) n (boundDigit d)).sum

theorem derivativeCount_eq (d : Degree) : derivativeCount d = passNum d := by
  cases d <;> decide +kernel

theorem derivativeCount_floor (d : Degree) :
    floorNum d * scaleN ^ (2 * 2 ^ logN d) ≤ derivativeCount d * 10 ^ 8 := by
  cases d <;> decide +kernel


/-- For the coefficients needed by the cutoff, the recurrence has
no negative summands, even before division by k*p_0. -/
theorem natural_balance (p : ℕ[X]) (n k : ℕ) (hk : k ≤ n) :
    (∑ i ∈ Finset.range k, ((n+1)*(i+1)-k) * p.coeff (i+1) * (p^n).coeff (k-(i+1))) =
      (k * p.coeff 0) * (p^n).coeff k := by
  have h : C n * (X * derivative p) * (p ^ n) = p * (X * derivative (p ^ n)) := by
    calc
      _ = X * (C (n : ℕ) * derivative p * (p ^ n)) := by ring
      _ = _ := by
        have hid := power_derivative_identity p n
        rw [Nat.cast_id] at hid
        rw [← hid]
        ring
  have he := congrArg (fun q : ℕ[X] => q.coeff k) h
  rw [coeff_product_range, coeff_product_range, Finset.sum_range_succ',
    Finset.sum_range_succ'] at he
  simp only [coeff_C_mul, scaled_derivative_coeff, Nat.cast_id, zero_mul, mul_zero, add_zero,
    Nat.sub_zero] at he
  apply Nat.add_left_cancel (n := ∑ i ∈ Finset.range k,
    p.coeff (i+1) * ((k-(i+1)) * (p^n).coeff (k-(i+1))))
  conv => rhs; rhs; rw [mul_comm k, mul_assoc]
  rw [← he, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i + 1 ≤ k := Finset.mem_range.mp hi
  have : k ≤ n * (i+1) := hk.trans (Nat.le_mul_of_pos_right n (by omega))
  have hadd : k - (i+1) + ((n+1)*(i+1) - k) = n * (i+1) := by rw [Nat.add_mul]; omega
  calc
    _ = (k - (i+1) + ((n+1)*(i+1) - k)) * p.coeff (i+1) * (p^n).coeff (k-(i+1)) := by ring
    _ = _ := by rw [hadd]; ring

theorem numerator_sum (p : List ℕ) (n k : ℕ) (cs : List ℕ) (z : ℕ) :
    numerator p n k cs z = ∑ i ∈ Finset.range z,
      ((n+1)*(i+1)-k) * p.getD (i+1) 0 * cs.getD i 0 := by
  induction z with
  | zero => simp [numerator]
  | succ i ih => rw [numerator, ih, Finset.sum_range_succ]

/-- Each division in the list recursion is exact.  At step k+1
the numerator is precisely (k+1)*p_0 times the new coefficient. -/
theorem numerator_exact (p : ℕ[X]) (b cs : List ℕ) (n k : ℕ) (hk : k + 1 ≤ n)
    (hb : ∀ j, j < 7 → b.getD j 0 = p.coeff j)
    (hcut : ∀ j, 7 ≤ j → p.coeff j = 0)
    (hi : ∀ i ≤ k, cs.getD i 0 = (p^n).coeff (k - i)) :
    numerator b n (k+1) cs (min (k+1) 6) = ((k+1)*b.getD 0 0) * (p^n).coeff (k+1) := by
  rw [hb 0 (by decide), numerator_sum, ← natural_balance p n _ hk]
  let f (i : ℕ) := ((n+1)*(i+1)-(k+1)) * p.coeff (i+1) * (p^n).coeff ((k+1)-(i+1))
  refine Eq.trans (b := ∑ i ∈ Finset.range (min (k+1) 6), f i) ?_ ?_
  · refine Finset.sum_congr rfl fun i h => ?_
    rw [Finset.mem_range] at h
    dsimp only [f]
    rw [hb _ (by omega), hi _ (by omega), Nat.succ_sub_succ_eq_sub]
  · apply Finset.sum_subset (Finset.range_mono (min_le_left _ _))
    intro i h hnot
    rw [Finset.mem_range] at h hnot
    simp [f, hcut (i+1) (by omega)]

theorem prefixReversed_correct (p : ℕ[X]) (b : List ℕ) (n k : ℕ) (hk : k ≤ n)
    (hb : ∀ j, j < 7 → b.getD j 0 = p.coeff j)
    (hcut : ∀ j, 7 ≤ j → p.coeff j = 0) (h0 : 0 < b.getD 0 0) :
    (∀ i ≤ k, (prefixReversed b n k).getD i 0 = (p^n).coeff (k - i)) ∧
      (prefixReversed b n k).sum = ∑ j ∈ Finset.range (k+1), (p^n).coeff j := by
  induction k with
  | zero =>
    have first : (b.getD 0 0)^n = (p^n).coeff 0 := by
      rw [hb 0 (by decide)]
      clear hk
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_succ, coeff_product_range]
        simp [ih]
    constructor
    · intro i hi
      obtain rfl : i = 0 := by omega
      exact first
    · rw [prefixReversed, List.sum_singleton, Finset.sum_range_one, first]
  | succ k ih =>
    obtain ⟨hp, hs⟩ := ih (by omega)
    have hnew : prefixReversed b n (k+1) = (p^n).coeff (k+1) :: prefixReversed b n k := by
      rw [prefixReversed]
      rw [numerator_exact p b _ n k hk hb hcut hp,
        Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.succ_pos k) h0)]
    rw [hnew]
    constructor
    · intro i hi
      cases i with
      | zero => rfl
      | succ i =>
        rw [Nat.succ_sub_succ_eq_sub]
        exact hp i (by omega)
    · rw [List.sum_cons, hs, Finset.sum_range_succ _ (k+1), add_comm]

private theorem bucketN_eq (a : ℕ → ℕ) (j m : ℕ) :
    bucketN a j m =
      ∑ i ∈ Finset.range m, if atomAbs i / 128 = j then a (atomAbs i) else 0 := by
  induction m with
  | zero => simp [bucketN]
  | succ m ih =>
    rw [bucketN, ih, Finset.sum_range_succ]
    rfl

/-- A common construction for both directions of interval rounding. -/
noncomputable def weightPolynomial (a : ℕ → ℕ) : ℕ[X] :=
  atomPoly (fun z => a z.natAbs) (fun z => z.natAbs / 128)

theorem weightPolynomial_coeff (a : ℕ → ℕ) (b : List ℕ)
    (hv : (List.range 7).map (fun j => bucketN a j 1681) = b)
    (j : ℕ) (hj : j < 7) : b.getD j 0 = (weightPolynomial a).coeff j := by
  rw [← hv, List.getD_eq_getElem _ _ (by simpa using hj),
    List.getElem_map, List.getElem_range, bucketN_eq, weightPolynomial, atomPoly, finsetSum_coeff]
  simp only [coeff_monomial, atom_natAbs]
  exact (Fin.sum_univ_eq_sum_range (fun i =>
    if atomAbs i / 128 = j then a (atomAbs i) else 0) 1681).symm

theorem weightPolynomial_cutoff (a : ℕ → ℕ) (j : ℕ) (hj : 7 ≤ j) :
    (weightPolynomial a).coeff j = 0 := by
  rw [weightPolynomial, atomPoly, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  have := atom_capped i
  rw [coeff_monomial, ite_eq_right (by omega : (atom i).natAbs / 128 ≠ j)]

/-- The exact polynomial on the integer lower weights. -/
noncomputable def lowerPolynomial (d : Degree) : ℕ[X] :=
  weightPolynomial (atomN d false)

theorem lowerPolynomial_coeff (d : Degree) (j : ℕ) (hj : j < 7) :
    (buckets d false).getD j 0 = (lowerPolynomial d).coeff j := by
  rw [lowerPolynomial]
  exact weightPolynomial_coeff (atomN d false) _ (bucket_values d false) j hj

theorem lowerPolynomial_cutoff (d : Degree) (j : ℕ) (hj : 7 ≤ j) :
    (lowerPolynomial d).coeff j = 0 := by
  rw [lowerPolynomial]
  exact weightPolynomial_cutoff (atomN d false) j hj

/-- All coefficients used for the second half, including both endpoints. -/
theorem lower_prefix (d : Degree) :
    let n := 2 ^ logN d
    let k := boundDigit d
    let cs := prefixReversed (buckets d false) n k
    (∀ i ≤ k, cs.getD i 0 = (lowerPolynomial d ^ n).coeff (k - i)) ∧
      cs.sum = low k (lowerPolynomial d ^ n) :=
  prefixReversed_correct (lowerPolynomial d) (buckets d false) (2 ^ logN d) (boundDigit d)
    (by cases d <;> decide) (lowerPolynomial_coeff d) (lowerPolynomial_cutoff d)
    (by cases d <;> decide)

/-- The derivative calculation counts the passing words without
using the packed integer computation. -/
theorem derivativeCount_passSum (d : Degree) :
    derivativeCount d = passSum (2 ^ logN d) (boundDigit d) (loAtom d) := by
  have htotal : (∑ i : Fin 1681, loAtom d (atom i)) = total d false := atom_sum_aux d false
  have hs := (lower_prefix d).2
  unfold derivativeCount passSum
  dsimp only
  rw [hs, htotal, lowerPolynomial, weightPolynomial, word_power, low_pmf]
  simp only [listScore, GateNumbers.digits_eq]
  rfl

open FalconQ64.Spec.Output (degreeN)
open FalconQ64.Math.GateNumbers (sigmaSig_range degreeN_eq)

/-- The recurrence alone certifies the same lower endpoint as
direct powering. It needs no bound from the packed computation. -/
theorem byDerivativeMass_lower (d : Degree) :
    (floorNum d : ℝ) / 10^8 ≤ byDerivativeMass d (sigmaSig (degreeN d)) := by
  rw [byDerivativeMass_eq d (by linarith [(sigmaSig_range d).1]), A_eq_passSum]
  have hm := passSum_scaled_lower d (atomWeight (sigmaSig (degreeN d))) (atom_lower d)
  rw [← derivativeCount_passSum, ← degreeN_eq d] at hm
  refine le_trans ?_ hm
  rw [degreeN_eq d]
  have hp : (0 : ℝ) < scaleN := by norm_num [scaleN]
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  exact_mod_cast derivativeCount_floor d

end FalconQ64.Math.FullUniform
