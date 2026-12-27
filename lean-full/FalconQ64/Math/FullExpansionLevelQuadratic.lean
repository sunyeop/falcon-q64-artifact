/-
Cauchy--Schwarz with the two evaluations of each affine form.
The exact slack is a sum of three squares with nonnegative weights.
-/
import FalconQ64.Math.FullExpansionLevelAffine

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Spec.Walk
open FalconQ64.Spec.Storage (ExpandedKey)
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.WalkError
open FalconQ64.Cert.Online (tauR RotationClose uR)
open FalconQ64.Math.FullExpansion.Factor (ξ)

noncomputable section

variable {S : Tables} {t : ExpandedKey} {n k d p : ℕ} {f g F G : Poly n}
  {b : Bool} {res : ℕ → ℤ} {z : History} {x : WalkPoly ℤ}

variable {c d' e s : ℝ}

theorem weighted_square (hc : 0 ≤ c) (hd : 0 ≤ d') (he : 0 ≤ e) (hs : 0 < s)
    (R L : ℝ) :
    (c + d' * R + e * L)^2 ≤
      (c + d' * s + e * s) * (c + d' * R^2 / s + e * L^2 / s) := by
  have hx : 0 ≤ c*d'/s * (R-s)^2 + c*e/s * (L-s)^2 + d'*e * (R-L)^2 := by positivity
  apply sub_nonneg.mp
  refine hx.trans_eq ?_
  field_simp
  ring

def quadratic (n : ℕ) (A : Form) (R L : ℝ) :=
  constant A + slopeR A * R^2 / Real.sqrt n + slopeL A * L^2 / Real.sqrt n

theorem Affine.square {A : Form} (h : Affine A) (hn : 0 < n) (R L : ℝ) :
    A 1 R L ^ 2 ≤ star n A * quadratic n A R L := by
  rw [h.eval, star, h.eval]
  exact weighted_square h.c h.d h.e (Real.sqrt_pos.mpr (by exact_mod_cast hn)) R L

theorem sum_square (x y : ℝ) : (x+y)^2 ≤ 5*x^2 + 5/4*y^2 := by
  linarith only [sq_nonneg (4*x-y)]

def K (n : ℕ) := 5 / 4 * (1 + ξ n)^2

theorem K_nonneg (n : ℕ) : 0 ≤ K n := by unfold K; positivity

theorem total_square (n k : ℕ) (hn : 0 < n) (R L : ℝ) :
    total n k R L ^ 2 ≤ 5 * ξ n ^ 2 * (R^2 + L^2) +
      K n * (star n (phi1 n k) * quadratic n (phi1 n k) R L +
        star n (phi2 n k) * quadratic n (phi2 n k) R L) := by
  obtain ⟨hr,hl⟩ := phi_affine n k
  unfold total
  refine (sum_square _ _).trans ?_
  rw [mul_pow, pair_sq, mul_pow, pair_sq, ← mul_assoc, ← mul_assoc (5/4)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (hr.square hn R L) (hl.square hn R L)) (K_nonneg _))

def intercept (n k : ℕ) :=
  K n * (star n (phi1 n k) * constant (phi1 n k) + star n (phi2 n k) * constant (phi2 n k))

def coefficient (n k : ℕ) (slope : Form → ℝ) :=
  5 * ξ n ^ 2 + K n *
    (star n (phi1 n k) * slope (phi1 n k) + star n (phi2 n k) * slope (phi2 n k)) / Real.sqrt n

def coeff (n k i : ℕ) :=
  if i < n then coefficient n k slopeR else coefficient n k slopeL

def trace (n k : ℕ) :=
  10 * (n : ℝ) * ξ n ^ 2 + K n *
    (star n (phi1 n k) * (star n (phi1 n k) - constant (phi1 n k)) +
     star n (phi2 n k) * (star n (phi2 n k) - constant (phi2 n k)))

theorem total_majorant (n k : ℕ) (hn : 0 < n) (R L : ℝ) :
    total n k R L ^ 2 ≤ intercept n k + (coefficient n k slopeR * R^2 +
      coefficient n k slopeL * L^2) := by
  refine (total_square n k hn R L).trans_eq ?_
  unfold intercept coefficient quadratic
  ring

theorem intercept_nonneg (n k : ℕ) : 0 ≤ intercept n k := by
  obtain ⟨a,b⟩ := phi_affine n k
  exact mul_nonneg (K_nonneg _) (add_nonneg (mul_nonneg (a.star_nonneg _) a.c)
    (mul_nonneg (b.star_nonneg _) b.c))

theorem coefficient_nonneg (n k : ℕ) (slope : Form → ℝ) (hs : ∀ A, Affine A → 0 ≤ slope A) :
    0 ≤ coefficient n k slope := by
  obtain ⟨a,b⟩ := phi_affine n k
  exact add_nonneg (by positivity) (div_nonneg (mul_nonneg (K_nonneg _)
    (add_nonneg (mul_nonneg (a.star_nonneg _) (hs _ a))
      (mul_nonneg (b.star_nonneg _) (hs _ b)))) (Real.sqrt_nonneg _))

theorem coeff_nonneg (n k i : ℕ) : 0 ≤ coeff n k i := by
  unfold coeff
  split
  · exact coefficient_nonneg n k slopeR (fun _ h => h.d)
  · exact coefficient_nonneg n k slopeL (fun _ h => h.e)

end

end FalconQ64.Math.FullExpansion.Level
