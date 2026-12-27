/-
Rows of the triangular factors are tested on the actual walk. At
an arbitrary target and integer history both factors act on the
same input. This uses cancellation in each exact return, including
the right polynomial whose return enters the root multiplier.
-/
import FalconQ64.Math.FullExpansionFactorEstimate

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Factor

open Matrix
open FalconQ64.Spec.Walk
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Math.StoredTreeGain
open FalconQ64.Math.CenterErrorProof
open FalconQ64.Math.Walk (fourierReturn walk_return_cancellation)

noncomputable section

variable {n L : ℕ}

theorem coefficients_zero (k : ℕ) : coefficients k 0 = 0 := by
  simpa using coefficients_smul k 0 0

theorem coefficients_neg (k : ℕ) (x : Signal) : coefficients k (-x) = -coefficients k x := by
  simpa using coefficients_smul k (-1) x

theorem coefficients_sub (k : ℕ) (x y : Signal) :
    coefficients k (x - y) = coefficients k x - coefficients k y := by
  rw [sub_eq_add_neg, coefficients_add, coefficients_neg, sub_eq_add_neg]

def residual (L : ℕ) (z : History) (cs : List ℝ) : Row (L + 1) :=
  fun i => (z (visit (L + 1) i) : ℝ) - cs.getD (visit (L + 1) i) 0

def input (n L : ℕ) (tg : Target) (z : History) : Row (L + 1) :=
  Sum.elim (coefficients L (-fourierReturn n tg.a1 z L 0))
    (coefficients L (-fourierReturn n tg.a0 (fun j => z (n + j)) L 0))

theorem residual_tree (hn : n = 2 ^ (L + 1)) (M : Family) (rm : Signal → Signal)
    (b : Bool) (r : ℕ → ℤ) (z : History) (u : Signal) :
    (coefficients L (-fourierReturn n r z L 0) - coefficients L u) ᵥ* (tree M b L 0 0).U =
      fun i => (z (visit L i) : ℝ) -
        cen (walkTree (exactArith (cor M) rm) n b r z L 0 0 u) (visit L i) := by
  rw [← coefficients_sub, action]
  funext i
  have hv := visit_lt L i
  have h := (sg_visits (cor M) rm (slotMul_corLin M) n b r z L 0 0
    (-fourierReturn n r z L 0) u (-fourierReturn n r z L 0 - u) (fun _ _ => rfl) _ hv).1
  have hz := negF_run M rm n b r z L 0 0 (-fourierReturn n r z L 0) (fun _ _ => rfl) _ hv
  have hn2 := sg_n2 n L hn
  have hidx : 2 * (n / 2 - 1 - ((0 + 1) * 2 ^ L - 1 - visit L i / 2)) + visit L i % 2 =
      visit L i := by rw [pow_succ] at hv; omega
  rw [hidx] at hz
  rw [← h, ← hz]
  rfl

theorem left_input (hn : n = 2 ^ (L + 1)) (M : Family) (w : Weights)
    (tg : Target) (z : History) :
    coefficients L (-fourierReturn n tg.a1 z L 0) ᵥ* correction L w =
      -coefficients L (walk (exactArith (cor M) (slotMul (2 ^ (L + 2)) w)) n tg z).leftIn := by
  let rm := slotMul (2 ^ (L + 2)) w
  let A := exactArith (cor M) rm
  let R := (walk A n tg z).right
  have hR : coefficients L R.ret = coefficients L (fourierReturn n tg.a1 z L 0) := by
    unfold R
    rw [walk_right_eq A hn.symm]
    apply coefficients_congr
    intro i hi
    have h := walk_return_cancellation (cor M) rm n true tg.a1 z L 0 0 (fun _ => 0) i hi
    rw [zero_add] at h
    exact h
  rw [coefficients_neg, neg_vecMul, ← hR, correction_mul]
  rfl

theorem residual_whole (hn : n = 2 ^ (L + 1)) (M : Family) (w : Weights)
    (tg : Target) (z : History) :
    input n L tg z ᵥ* (whole M w L).U =
      residual L z ((walk (exactArith (cor M) (slotMul (2 ^ (L + 2)) w)) n tg z).centers n) := by
  let rm := slotMul (2 ^ (L + 2)) w
  let A := exactArith (cor M) rm
  have h := walk_centers_getD (walk A n tg z) n (walk_right_len A hn.symm tg z)
    (walk_left_len A hn.symm tg z) 0
  have hr := residual_tree hn M rm true tg.a1 z 0
  rw [coefficients_zero, sub_zero] at hr
  change Sum.elim (coefficients L (-fourierReturn n tg.a1 z L 0))
    (coefficients L (-fourierReturn n tg.a0 (fun j => z (n + j)) L 0)) ᵥ*
      (node (tree M true L 0 0) (tree M false L 0 0) (correction L w)).U = _
  rw [row, left_input hn M w tg z, ← sub_eq_add_neg, hr,
    residual_tree hn M rm false tg.a0 (fun j => z (n + j)) (walk A n tg z).leftIn]
  funext i
  change Slots L ⊕ Slots L at i
  cases i with
  | inl i =>
    have hi := visit_lt L i
    change _ = (z (visit L i) : ℝ) - ((walk A n tg z).centers n).getD (visit L i) 0
    rw [h _ (by omega), ite_eq_left (by omega), walk_right_eq A hn.symm]
    rfl
  | inr i =>
    have hi := visit_lt L i
    change _ = (z (2 ^ (L + 1) + visit L i) : ℝ) -
      ((walk A n tg z).centers n).getD (2 ^ (L + 1) + visit L i) 0
    rw [← hn, h _ (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left,
      walk_left_eq A hn.symm]
    rfl

theorem residual_ideal (hn : n = 2 ^ (L + 1)) (f g F G : Poly n) (tg : Target) (z : History) :
    input n L tg z ᵥ* (ideal f g F G L).U =
      residual L z (cIdeal (Math.Walk.idealTreeOf f g F G) n tg z) := by
  have h := residual_whole hn (exactFamily f g F G) (rootExact f g F G) tg z
  rw [root_exact _ _ _ _ hn] at h
  exact h

theorem residual_stored (hn : n = 2 ^ (L + 1)) (S : Tables) (t : Spec.Storage.ExpandedKey)
    (ht : t.n = n) (tg : Target) (z : History) :
    input n L tg z ᵥ* (stored S t n L).U = residual L z (cStored S t tg z) := by
  have h := residual_whole hn (storedMult S t) (rootStored n t) tg z
  rw [root_stored ht hn] at h
  rw [cStored, ht]
  exact h

end
end FalconQ64.Math.FullExpansion.Factor
