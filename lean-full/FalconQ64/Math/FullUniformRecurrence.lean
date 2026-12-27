/-
Uniform hashed target.  Extract the second coefficient calculation of
check80.py from P (P^n)' = n P' P^n.  The signs in the recurrence are
real subtractions, even if (n+1)j < k.  No coefficient accuracy or
agreement between the two calculations is assumed.
-/
import FalconQ64.Math.FullUniformPolynomial

set_option autoImplicit false

noncomputable section

namespace FalconQ64.Math.FullUniform

open Polynomial
open FalconQ64.Spec (Degree)
open FalconQ64.Spec.Output (degreeN Kn)
open FalconQ64.Cert.ProductGrid (atom)
open FalconQ64.Math.GateNumbers (sigmaSig_range)

theorem bucket_zero_pos {s : ℝ} (hs : 0 < s) : 0 < bucket s 0 := by
  unfold bucket
  apply Finset.sum_pos' (fun i _ => (atomWeight_pos hs _).le)
  exact ⟨⟨840, by decide⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩,
    atomWeight_pos hs _⟩

theorem coeff_product_range {R : Type} [CommSemiring R] (p q : R[X]) (k : ℕ) :
    (p * q).coeff k = ∑ j ∈ Finset.range (k + 1), p.coeff j * q.coeff (k - j) := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j) k

theorem P_power_zero (s : ℝ) (n : ℕ) :
    (P s ^ n).coeff 0 = bucket s 0 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, coeff_product_range]
    simp [P_coeff, ih, pow_succ]

theorem scaled_derivative_coeff {R : Type} [CommSemiring R] (p : R[X]) (k : ℕ) :
    (X * derivative p).coeff k = k * p.coeff k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

/-- Coefficient of t^k in t(n P' P^n - P (P^n)'). -/
theorem P_power_balance (s : ℝ) (n k : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
      (((n : ℝ) + 1) * j - k) * bucket s j * (P s ^ n).coeff (k - j) = 0 := by
  have h : C (n : ℝ) * (X * derivative (P s)) * (P s ^ n) =
      P s * (X * derivative (P s ^ n)) := by
    calc
      _ = X * (C (n : ℝ) * derivative (P s) * (P s ^ n)) := by ring
      _ = _ := by rw [← P_derivative]; ring
  have he := congrArg (fun p : ℝ[X] => p.coeff k) h
  rw [coeff_product_range, coeff_product_range] at he
  refine Eq.trans ?_ (sub_eq_zero.mpr he)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [coeff_C_mul, scaled_derivative_coeff, scaled_derivative_coeff, Nat.cast_sub hle, P_coeff]
  ring

/-- Exactly the indices 1 through min(k,6) used for the update. -/
def coefficientStep (s : ℝ) (n k : ℕ) (c : ℕ → ℝ) : ℝ :=
  (∑ j ∈ Finset.Ico 1 (min k 6 + 1), (((n : ℝ) + 1) * j - k) * bucket s j * c (k - j)) /
    (k * bucket s 0)

theorem P_power_step {s : ℝ} (hs : 0 < s) (n k : ℕ) (hk : 0 < k) :
    (P s ^ n).coeff k = coefficientStep s n k (P s ^ n).coeff := by
  have h0 : 0 < (k : ℝ) * bucket s 0 :=
    mul_pos (Nat.cast_pos.mpr hk) (bucket_zero_pos hs)
  unfold coefficientStep
  rw [eq_div_iff h0.ne']
  let f (j : ℕ) := (((n : ℝ) + 1) * j - k) * bucket s j * (P s ^ n).coeff (k - j)
  have hcut : ∑ j ∈ Finset.Ico 1 (min k 6 + 1), f j = ∑ j ∈ Finset.Ico 1 (k + 1), f j := by
    apply Finset.sum_subset
    · intro i hi
      rw [Finset.mem_Ico] at hi ⊢
      omega
    · intro i hi hnot
      rw [Finset.mem_Ico] at hi hnot
      simp [f, bucket_zero s i (by omega)]
  rw [hcut, Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ (Nat.zero_le k)),
    show ∑ j ∈ Finset.range (k + 1), f j = 0 from P_power_balance s n k]
  simp only [Finset.sum_range_one, f, Nat.cast_zero, Nat.sub_zero]
  ring

theorem coefficientStep_congr (s : ℝ) (n k : ℕ) {a b : ℕ → ℝ}
    (h : ∀ i < k, a i = b i) : coefficientStep s n k a = coefficientStep s n k b := by
  unfold coefficientStep
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Ico] at hj
  rw [h (k - j) (by omega)]

/-- This definition refers only to the seven buckets and earlier indices.
The fallback outside the prefix is never used by coefficientStep. -/
def byDerivative (s : ℝ) (n k : ℕ) : ℝ :=
  if k = 0 then bucket s 0 ^ n
  else coefficientStep s n k (fun i => if _h : i < k then byDerivative s n i else 0)
termination_by k

theorem byDerivative_zero (s : ℝ) (n : ℕ) : byDerivative s n 0 = bucket s 0 ^ n := by
  rw [byDerivative, ite_eq_left rfl]

theorem byDerivative_step (s : ℝ) (n k : ℕ) (hk : 0 < k) :
    byDerivative s n k = coefficientStep s n k (byDerivative s n) := by
  conv => lhs; rw [byDerivative, ite_eq_right hk.ne']
  apply coefficientStep_congr
  intro i hi
  exact dite_eq_left hi

/-- Direct powering and the derivative recursion agree at every index.
In particular the first K_n coefficients agree without a tolerance. -/
theorem byDerivative_eq {s : ℝ} (hs : 0 < s) (n k : ℕ) :
    byDerivative s n k = (P s ^ n).coeff k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact (byDerivative_zero s n).trans (P_power_zero s n).symm
    · exact (byDerivative_step s n k hk).trans
        ((coefficientStep_congr s n k ih).trans (P_power_step hs n k hk).symm)

def byDerivativeMass (d : Degree) (s : ℝ) : ℝ :=
  (∑ j ∈ Finset.range 7, bucket s j) ^ degreeN d *
    ∑ k ∈ Finset.range (Kn d), byDerivative s (degreeN d) k

theorem P_eval_buckets (s : ℝ) : (P s).eval 1 = ∑ j ∈ Finset.range 7, bucket s j := by
  rw [P_buckets]
  simp [eval_finsetSum, eval_monomial]

theorem byDerivativeMass_eq (d : Degree) {s : ℝ} (hs : 0 < s) :
    byDerivativeMass d s = A d s := by
  unfold byDerivativeMass A
  simp_rw [byDerivative_eq hs, P_eval_buckets]

end FalconQ64.Math.FullUniform
