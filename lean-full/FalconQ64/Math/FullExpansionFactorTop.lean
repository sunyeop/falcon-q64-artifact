/-
The last two formulas of Appendix D.6, with the actual subtree
errors before any affine relaxation. These formulas use the new
xi, chi1, chi2, L0, g_n and the original fixed-point arithmetic.
-/
import FalconQ64.Math.FullExpansionFactorTopInput

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Factor

open Matrix
open FalconQ64.Spec.Walk
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.WalkError (toR wnorm subCenterErr)
open FalconQ64.Math.CenterErrorProof (walk_left_eq walk_left_len cen slt left_triangle rho_split
  walkTree_slot centerDiffBy_eq)
open FalconQ64.Math.StoredTreeGain (centerDiff leafSigma slotF sg_visits slotMul_corLin shiftF)
open FalconQ64.Cert.Online (uR)

noncomputable section

variable {n L : ℕ} {f g F G : Poly n} {S : Tables} {t : Spec.Storage.ExpandedKey}

def leftRun (S : Tables) (t : Spec.Storage.ExpandedKey) (n L : ℕ) (tg : Target) (z : History)
    (x : Signal) := walkTree (storedArith S t) n false tg.a0 (fun i => z (n + i)) L 0 0 x

def leftError (S : Tables) (t : Spec.Storage.ExpandedKey) (n L : ℕ) (tg : Target) (z : History) :=
  let A := fixedWalk S t n tg z
  subCenterErr t A.left (leftRun S t n L tg z (toR A.leftIn))

def Φ₂ (S : Tables) (t : Spec.Storage.ExpandedKey) (n L : ℕ) (tg : Target) (z : History) :=
  leftError S t n L tg z + second n * resultError S t n tg z + 2 * uR * shiftBound n n

theorem left_difference (S : Tables) (t : Spec.Storage.ExpandedKey) (n L : ℕ)
    (tg : Target) (z : History) (u v : Signal) :
    centerDiff t (leftRun S t n L tg z u) (leftRun S t n L tg z v) =
      length (represented t n false L 0)
        (coefficients L (u - v) ᵥ* (storedTree S t false L 0 0).U) := by
  have hl (x : Signal) : (leftRun S t n L tg z x).visits.length = 2 ^ (L + 1) :=
    Math.Walk.walkTree_len _ _ _ _ _ _ _ _ _
  let C := cor (storedMult S t)
  have h (j : ℕ) (hj : j < 2 ^ (L + 1)) :
      cen (leftRun S t n L tg z u) j - cen (leftRun S t n L tg z v) j =
        shiftF C false L 0 0 (u - v) j ∧
      slt (leftRun S t n L tg z u) j = slotF n false L 0 j :=
    sg_visits C (storedRoot t) (slotMul_corLin (storedMult S t)) n false tg.a0
      (fun i => z (n + i)) L 0 0 u v (u - v) (fun _ _ => rfl) j hj
  rw [centerDiff, centerDiffBy_eq _ _ _ _ (hl u) (hl v), storedTree, action, length]
  congr 1
  let φ (j : ℕ) := (shiftF C false L 0 0 (u - v) j / wordWidth t (slotF n false L 0 j)) ^ 2
  refine Eq.trans ?_ (sum_visit L φ).symm
  apply Finset.sum_congr rfl
  intro i hi
  have hh := h i (Finset.mem_range.mp hi)
  unfold φ
  rw [hh.1, hh.2, div_pow]
  rfl

theorem Estimate.left_bound (h : Estimate S t f g F G L) (hk : KeyCond n f g F G)
    (hr : Round t n) (tg : Target) (z : History) :
    subCenterErr t (fixedWalk S t n tg z).left (storedWalk S t n tg z).left ≤ Φ₂ S t n L tg z := by
  let A := fixedWalk S t n tg z
  let B := storedWalk S t n tg z
  let B' := leftRun S t n L tg z (toR A.leftIn)
  have hl : B'.visits.length = n := by
    unfold B' leftRun
    rw [Math.Walk.walkTree_len, ← h.size]
  have tri := left_triangle t A.left B.left B' n (walk_left_len _ h.size.symm tg z)
    (walk_left_len _ h.size.symm tg z) hl (by
      intro j hj
      unfold B' leftRun A fixedWalk
      rw [walk_left_eq _ h.size.symm, walkTree_slot _ _ _ _ _ _ _ _ _ (by rwa [← h.size]),
        walkTree_slot _ _ _ _ _ _ _ _ _ (by rwa [← h.size])])
  have hB : B.left = leftRun S t n L tg z B.leftIn := walk_left_eq _ h.size.symm tg z
  have hm : centerDiff t B' B.left ≤ second n * resultError S t n tg z + 2 * uR * shiftBound n n := by
    rw [hB, left_difference]
    exact h.shift_difference hk hr A.right.ret B.right.ret
  rw [Φ₂, add_assoc]
  exact tri.trans (add_le_add le_rfl hm)

theorem energy_split (S : Tables) (t : Spec.Storage.ExpandedKey) (n : ℕ) (tg : Target) (z : History) :
    (∑ i ∈ Finset.range (2 * n), stdResidual S t tg z i ^ 2) =
      residualNorm S t n tg z 0 ^ 2 + residualNorm S t n tg z n ^ 2 := by
  have h (a : ℕ) : 0 ≤ ∑ i ∈ Finset.range n, stdResidual S t tg z (a + i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [two_mul, Finset.sum_range_add, residualNorm, residualNorm, Real.sq_sqrt (h 0), Real.sq_sqrt (h n)]
  simp only [Nat.zero_add]

theorem Estimate.rounding_bound (h : Estimate S t f g F G L) (hk : KeyCond n f g F G)
    (hr : Round t n) (tg : Target) (z : History) :
    rounding S t n tg z ≤ Real.sqrt (rightError S t n tg z ^ 2 + Φ₂ S t n L tg z ^ 2) := by
  have he := rho_split (S := S) h.degree h.size.symm tg z
  rw [rounding]
  unfold fixed
  rw [he]
  exact Real.sqrt_le_sqrt (add_le_add le_rfl
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (h.left_bound hk hr tg z) 2))

def topBound (S : Tables) (t : Spec.Storage.ExpandedKey) (n L : ℕ) (tg : Target) (z : History) :=
  ξ n * Real.sqrt (residualNorm S t n tg z 0 ^ 2 + residualNorm S t n tg z n ^ 2) +
    (1 + ξ n) * Real.sqrt (rightError S t n tg z ^ 2 + Φ₂ S t n L tg z ^ 2)

theorem Estimate.on_circuit (h : Estimate S t f g F G L) (hk : KeyCond n f g F G)
    (hr : Round t n) (tg : Target) (z : History) :
    Real.sqrt (CenterError.centerDisp S t (Math.Walk.idealTreeOf f g F G) n tg z) ≤
      topBound S t n L tg z := by
  apply (h.fixed_ideal_close tg z).trans
  rw [energy_split, topBound]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.rounding_bound hk hr tg z)
    (add_nonneg zero_le_one (ξ_nonneg n)))

end
end FalconQ64.Math.FullExpansion.Factor
