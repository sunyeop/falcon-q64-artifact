/-
The left input of the virtual fixed-point traversal. The exact
stored product, the right output error and the root's arithmetic
error are kept separate.
-/
import FalconQ64.Math.FullExpansionFactorRootTransfer

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Factor

open Matrix
open FalconQ64.Spec.Walk
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.WalkError (toR wdist wnorm)
open FalconQ64.Cert.Online (uR)

noncomputable section

variable {n L : ℕ} {f g F G : Poly n} {S : Tables} {t : Spec.Storage.ExpandedKey}

def Round (t : Spec.Storage.ExpandedKey) (n : ℕ) : Prop :=
  ∀ x, wdist n (fxRootMul t x) (storedRoot t (toR x)) ≤ 2 * uR

def productError (t : Spec.Storage.ExpandedKey) (x : WalkPoly ℤ) :=
  toR (fxRootMul t x) - storedRoot t (toR x)

def topInput (S : Tables) (t : Spec.Storage.ExpandedKey) (n : ℕ) (tg : Target) (z : History) :=
  first n * (residualNorm S t n tg z 0 + rightError S t n tg z) +
    plain n * resultError S t n tg z + 2 * uR

theorem coefficients_M (hn : n = 2 ^ (L + 1)) (ht : t.n = n) (x : Signal) :
    coefficients L x ᵥ* M n L t = coefficients L (storedRoot t x) := by
  rw [M, correction_mul, root_stored ht hn]

theorem product_difference (hn : n = 2 ^ (L + 1)) (ht : t.n = n) (x : WalkPoly ℤ) (y : Signal) :
    coefficients L (toR (fxRootMul t x) - storedRoot t y) =
      coefficients L (toR x - y) ᵥ* M n L t + coefficients L (productError t x) := by
  simp only [productError, coefficients_sub, sub_vecMul, coefficients_M hn ht]
  abel

theorem error_length (hn : n = 2 ^ (L + 1)) (x : WalkPoly ℤ) (y : Signal) :
    length (unit L) (coefficients L (toR x - y)) = wdist n x y := by
  rw [parseval, ← hn]
  rfl

theorem rounding_length (hn : n = 2 ^ (L + 1)) (hr : Round t n) (x : WalkPoly ℤ) :
    length (unit L) (coefficients L (productError t x)) ≤ 2 * uR := by
  rw [productError, error_length hn]
  exact hr x

theorem Estimate.exact_input (h : Estimate S t f g F G L) (hk : KeyCond n f g F G)
    (tg : Target) (z : History) :
    length (unit L) (coefficients L (storedWalk S t n tg z).leftIn) ≤
      first n * (residualNorm S t n tg z 0 + rightError S t n tg z) := by
  let B := storedWalk S t n tg z
  have he : B.leftIn = storedRoot t B.right.ret := rfl
  change length _ (coefficients L B.leftIn) ≤ _
  rw [he, ← coefficients_M h.size h.degree, right_return h.size S t tg z, vecMul_vecMul]
  exact (h.first_gain hk _).trans (mul_le_mul_of_nonneg_left
    (right_length h.size S t h.degree tg z) (by unfold first; split <;> norm_num))

theorem Estimate.input_difference (h : Estimate S t f g F G L) (hk : KeyCond n f g F G)
    (hr : Round t n) (x : WalkPoly ℤ) (y : Signal) :
    length (unit L) (coefficients L (toR (fxRootMul t x) - storedRoot t y)) ≤
      plain n * wdist n x y + 2 * uR := by
  rw [product_difference h.size h.degree]
  refine (length_add ..).trans (add_le_add ?_ (rounding_length h.size hr x))
  rw [← error_length h.size]
  exact plain_gain hk h.size h.root _

theorem Estimate.input_bound (h : Estimate S t f g F G L) (hk : KeyCond n f g F G)
    (hr : Round t n) (tg : Target) (z : History) :
    wnorm n (fixedWalk S t n tg z).leftIn ≤ topInput S t n tg z := by
  let A := fixedWalk S t n tg z
  let B := storedWalk S t n tg z
  have he : wnorm n A.leftIn = length (unit L) (coefficients L (toR A.leftIn)) := by
    rw [parseval, ← h.size]
    rfl
  have hs : coefficients L (toR A.leftIn) =
      coefficients L B.leftIn + coefficients L (toR A.leftIn - B.leftIn) := by
    rw [coefficients_sub]; abel
  rw [he, hs, topInput, add_assoc]
  exact (length_add ..).trans (add_le_add (h.exact_input hk tg z)
    (h.input_difference hk hr A.right.ret B.right.ret))

theorem Estimate.shift_difference (h : Estimate S t f g F G L) (hk : KeyCond n f g F G)
    (hr : Round t n) (x : WalkPoly ℤ) (y : Signal) :
    length (represented t n false L 0)
      (coefficients L (toR (fxRootMul t x) - storedRoot t y) ᵥ* (storedTree S t false L 0 0).U) ≤
      second n * wdist n x y + 2 * uR * shiftBound n n := by
  rw [product_difference h.size h.degree, add_vecMul, vecMul_vecMul]
  refine (length_add ..).trans (add_le_add ?_ ?_)
  · rw [← error_length h.size]
    exact h.second_gain hk _
  · have hs := h.shift_gain hk false (k := L) (d := 0) (p := 0) rfl (by decide)
      (coefficients L (productError t x))
    rw [← h.size] at hs
    refine hs.trans ?_
    rw [mul_comm (2 * uR)]
    refine mul_le_mul_of_nonneg_left (rounding_length h.size hr x) ?_
    have hp := signingScale_pos n
    have hc := gainCap_pos
    unfold shiftBound
    positivity

end
end FalconQ64.Math.FullExpansion.Factor
