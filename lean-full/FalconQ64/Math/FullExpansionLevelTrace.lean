/-
The exact intercept and sum of coefficients in Theorem 3. The first
n weights are identical, as are the last n, with no dependence on
the target, the history, or the particular admitted key.
-/
import FalconQ64.Math.FullExpansionLevelQuadratic

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Spec.Walk
open FalconQ64.Spec.Storage (ExpandedKey)
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.WalkError
open FalconQ64.Cert.Online (tauR RotationClose uR)
open FalconQ64.Math.FullExpansion.Factor (residualNorm ξ)
open FalconQ64.Math.CenterError (centerDisp)

noncomputable section

variable {S : Tables} {t : ExpandedKey} {n k d p : ℕ} {f g F G : Poly n}
  {b : Bool} {res : ℕ → ℤ} {z : History} {x : WalkPoly ℤ}

theorem trace_identity (n k : ℕ) (hn : 0 < n) :
    (n:ℝ)*coefficient n k slopeR + (n:ℝ)*coefficient n k slopeL = trace n k := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have he (x : ℝ) : (n:ℝ) * (x / Real.sqrt n) = x * Real.sqrt n := by
    rw [← mul_div_assoc, div_eq_iff hs.ne', mul_assoc, ← sq, Real.sq_sqrt (by positivity), mul_comm]
  obtain ⟨ha,hb⟩ := phi_affine n k
  rw [trace, ha.star_diff, hb.star_diff]
  unfold coefficient
  rw [mul_add (n:ℝ), mul_add (n:ℝ), he, he]
  ring

theorem coeff_sum (n k : ℕ) (hn : 0 < n) :
    ∑ i ∈ Finset.range (2*n), coeff n k i = trace n k := by
  rw [two_mul, Finset.sum_range_add, ← trace_identity n k hn]
  have hr : ∑ i ∈ Finset.range n, coeff n k i = ∑ _i ∈ Finset.range n, coefficient n k slopeR := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    simp only [coeff, Finset.mem_range.mp hi, ↓reduceIte]
  have hl : ∑ i ∈ Finset.range n, coeff n k (n+i) = ∑ _i ∈ Finset.range n, coefficient n k slopeL := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [coeff, show ¬ n+i < n by omega, ↓reduceIte]
  rw [hr, hl]
  simp

theorem coeff_residuals (S : Tables) (t : ExpandedKey) (n k : ℕ) (tg : Target) (z : History) :
    ∑ i ∈ Finset.range (2*n), coeff n k i * stdResidual S t tg z i ^ 2 =
      coefficient n k slopeR * residualNorm S t n tg z 0 ^ 2 +
      coefficient n k slopeL * residualNorm S t n tg z n ^ 2 := by
  have hp (a : ℕ) : 0 ≤ ∑ i ∈ Finset.range n, stdResidual S t tg z (a+i)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [two_mul, Finset.sum_range_add, residualNorm, residualNorm, Real.sq_sqrt (hp 0),
    Real.sq_sqrt (hp n), Finset.mul_sum, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    simp only [coeff, Finset.mem_range.mp hi, ↓reduceIte, Nat.zero_add]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [coeff, show ¬ n+i < n by omega, ↓reduceIte]

theorem Context.all_histories (h : Context S t f g F G) (tg : Target) (z : History) :
    centerDisp S t (Math.Walk.idealTreeOf f g F G) n tg z ≤
      intercept n (leafLevel n) +
      ∑ i ∈ Finset.range (2*n), coeff n (leafLevel n) i * stdResidual S t tg z i ^ 2 := by
  have hn : 0 < n := by have := h.cert.key.deg; omega
  have ht := h.top tg z
  have hp := (Real.sqrt_le_iff.mp ht).2
  rw [coeff_residuals]
  exact hp.trans (total_majorant n (leafLevel n) hn _ _)

end

end FalconQ64.Math.FullExpansion.Level
