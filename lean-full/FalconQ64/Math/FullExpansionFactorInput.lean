/-
The common triangular input is the integer history minus the
coefficient target (a₀,a₁)/q, both put in sampling order. Widths
use the stepSlot permutation of the same traversal.
-/
import FalconQ64.Math.FullExpansionFactorWalk

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Factor

open FalconQ64.Spec.Walk
open FalconQ64.Math.StoredTreeGain
open FalconQ64.Math.CenterErrorProof (exSplit_neg_merge)
open FalconQ64.Math.Walk (fourierReturn)

noncomputable section

variable {n L : ℕ}

def position (k p j : ℕ) := (p + 1) * 2 ^ k - 1 - j / 2

theorem right_position (k p j : ℕ) : position (k + 1) p j = position k (2 * p + 1) j := by
  unfold position
  rw [show (p + 1) * 2 ^ (k + 1) = (2 * p + 1 + 1) * 2 ^ k by ring]

theorem left_position (k p j : ℕ) :
    position (k + 1) p (2 ^ (k + 1) + j) = position k (2 * p) j := by
  unfold position
  rw [show (p + 1) * 2 ^ (k + 1) = (2 * p + 1) * 2 ^ k + 2 ^ k by ring, pow_succ]
  omega

theorem slot_position (n : ℕ) (b : Bool) (k p : ℕ) (i : Slots k) :
    slotF n b k p (visit k i) =
      if b then n / 2 + position k p (visit k i) else position k p (visit k i) := by
  induction k generalizing p with
  | zero =>
    change Fin 2 at i
    fin_cases i <;> simp [slotF, visit, position]
  | succ k ih =>
    change Slots k ⊕ Slots k at i
    cases i with
    | inl i =>
      simp only [visit, Sum.elim_inl, slotF, visit_lt k i, ite_true, right_position]
      exact ih _ _
    | inr i =>
      simp only [visit, Sum.elim_inr, slotF, ite_eq_right (show ¬ (2 ^ (k + 1) + visit k i < 2 ^ (k + 1)) by omega),
        Nat.add_sub_cancel_left, left_position]
      exact ih _ _

theorem return_coordinates (n : ℕ) (r : ℕ → ℤ) (z : History) (k p : ℕ) (i : Slots k) :
    let j := visit k i
    let a := position k p j
    coefficients k (-fourierReturn n r z k p) i =
      (z (2 * (n / 2 - 1 - a) + j % 2) : ℝ) -
        (r (leafCoord n a + j % 2 * (n / 2)) : ℝ) / 12289 := by
  induction k generalizing p with
  | zero =>
    change Fin 2 at i
    fin_cases i <;> simp [coefficients, visit, fourierReturn, position]
  | succ k ih =>
    let e := fourierReturn n r z k (2 * p)
    let o := fourierReturn n r z k (2 * p + 1)
    have hs (i : ℕ) (hi : i < 2 ^ (k + 1)) :=
      exSplit_neg_merge (2 ^ k) e o i (by rwa [← pow_succ'])
    have hc : coefficients (k + 1) (-fourierReturn n r z (k + 1) p) =
        Sum.elim (coefficients k (-o)) (coefficients k (-e)) := by
      rw [coefficients, fourierReturn, show 2 ^ (k + 2) = 4 * 2 ^ k by ring]
      refine congrArg₂ Sum.elim (coefficients_congr _ _ _ ?_) (coefficients_congr _ _ _ ?_)
      · exact fun i hi => (hs i hi).2
      · exact fun i hi => (hs i hi).1
    rw [hc]
    change Slots k ⊕ Slots k at i
    cases i with
    | inl i =>
      simp only [visit, Sum.elim_inl, right_position]
      exact ih _ _
    | inr i =>
      have h : (2 ^ (k + 1) + visit k i) % 2 = visit k i % 2 := by rw [pow_succ]; omega
      simp only [visit, Sum.elim_inr, left_position, h]
      exact ih _ _

def localTarget (n : ℕ) (r : ℕ → ℤ) (j : ℕ) :=
  (r (leafCoord n (stepPos n j) + j % 2 * (n / 2)) : ℝ) / 12289

def target (n : ℕ) (tg : Target) (i : ℕ) :=
  if i < n then localTarget n tg.a1 i else localTarget n tg.a0 (i - n)

theorem position_zero (hn : n = 2 ^ (L + 1)) (j : ℕ) :
    position L 0 j = stepPos n j := by simp [position, stepPos, sg_n2 n L hn]

theorem input_local (hn : n = 2 ^ (L + 1)) (r : ℕ → ℤ) (z : History) (i : Slots L) :
    coefficients L (-fourierReturn n r z L 0) i =
      (z (visit L i) : ℝ) - localTarget n r (visit L i) := by
  have h := return_coordinates n r z L 0 i
  have hi := visit_lt L i
  have hN := sg_n2 n L hn
  have hj : 2 * (n / 2 - 1 - stepPos n (visit L i)) + visit L i % 2 = visit L i := by
    unfold stepPos
    rw [pow_succ] at hi
    omega
  simpa only [position_zero hn, hj, localTarget] using h

theorem input_eq (hn : n = 2 ^ (L + 1)) (tg : Target) (z : History) :
    input n L tg z = fun i => (z (visit (L + 1) i) : ℝ) - target n tg (visit (L + 1) i) := by
  funext i
  change Slots L ⊕ Slots L at i
  cases i with
  | inl i =>
    have hi : visit L i < n := by rw [hn]; exact visit_lt L i
    simp only [input, visit, Sum.elim_inl, target, hi, ite_true]
    exact input_local hn _ _ i
  | inr i =>
    have hi : ¬ n + visit L i < n := by omega
    simp only [input, visit, Sum.elim_inr, target, ← hn, ite_eq_right hi, Nat.add_sub_cancel_left]
    exact input_local hn tg.a0 (fun j => z (n + j)) i

theorem widths_eq (hn : n = 2 ^ (L + 1)) (s : ℕ → ℝ) (i : Slots (L + 1)) :
    widths s n L i = s (stepSlot n (visit (L + 1) i)) := by
  change Slots L ⊕ Slots L at i
  cases i with
  | inl i =>
    have hi : visit L i < n := by rw [hn]; exact visit_lt L i
    simp only [widths, scales, visit, Sum.elim_inl, slot_position, position_zero hn,
      ite_true, stepSlot, hi]
  | inr i =>
    have hi : ¬ n + visit L i < n := by omega
    simp only [widths, scales, visit, Sum.elim_inr, slot_position, position_zero hn,
      Bool.false_eq_true, ite_false, ← hn, stepSlot, ite_eq_right hi, Nat.add_sub_cancel_left]

end
end FalconQ64.Math.FullExpansion.Factor
