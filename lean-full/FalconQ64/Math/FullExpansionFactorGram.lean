/-
The triangular matrix of the walk is the factor of the Gram matrix
of the NTRU coefficient basis. Rows use traversal order, while the
columns retain the two polynomial blocks. Both the ideal and the
stored matrices have diagonal one and vanish below the diagonal.
-/
import FalconQ64.Math.FullExpansionFactorCenter

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Factor

open Matrix
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.IdealGeometry
open FalconQ64.Math.StoredTreeGain (idealSigma)

noncomputable section

variable {n L k : ℕ} {f g F G : Poly n}

def UnitUpper (k : ℕ) (A : Matrix (Slots k) (Slots k) ℝ) : Prop :=
  ∀ i j, visit k j ≤ visit k i → A i j = if j = i then 1 else 0

theorem upper_node {r l : UnitFactor (Slots k)} (C : Matrix (Slots k) (Slots k) ℝ)
    (hr : UnitUpper k r.U) (hl : UnitUpper k l.U) : UnitUpper (k + 1) (node r l C).U := by
  intro i j h
  change Slots k ⊕ Slots k at i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change r.U i j = if (Sum.inl j : Slots k ⊕ Slots k) = Sum.inl i then 1 else 0
      simpa using hr i j h
    | inr j =>
      change 2 ^ (k + 1) + visit k j ≤ visit k i at h
      have := visit_lt k i
      omega
  | inr i =>
    cases j with
    | inl j =>
      change (0 : ℝ) = if (Sum.inl j : Slots k ⊕ Slots k) = Sum.inr i then 1 else 0
      simp
    | inr j =>
      change 2 ^ (k + 1) + visit k j ≤ 2 ^ (k + 1) + visit k i at h
      change l.U i j = if (Sum.inr j : Slots k ⊕ Slots k) = Sum.inr i then 1 else 0
      simpa using hl i j (by omega)

theorem upper_tree (M : Family) (b : Bool) (k d p : ℕ) : UnitUpper k (tree M b k d p).U := by
  induction k generalizing d p with
  | zero =>
    intro i j _
    change (1 : Matrix (Slots 0) (Slots 0) ℝ) i j = _
    rw [Matrix.one_apply]
    by_cases h : i = j
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  | succ k ih => exact upper_node _ (ih _ _) (ih _ _)

theorem upper_whole (M : Family) (w : Weights) (L : ℕ) :
    UnitUpper (L + 1) (whole M w L).U :=
  upper_node _ (upper_tree M true L 0 0) (upper_tree M false L 0 0)

/-- The concrete residual matrix from IdealGeometry, reindexed. -/
theorem entry (hn : n = 2 ^ (L + 1)) (f g F G : Poly n) (i j : Slots (L + 1)) :
    (ideal f g F G L).U i j = ig_U f g F G (visit (L + 1) i) (visit (L + 1) j) := by
  let z := ig_e (visit (L + 1) i)
  have h := residual_ideal hn f g F G ig_tg0 z
  have hu : input n L ig_tg0 z = fun j => if j = i then 1 else 0 := by
    rw [input_eq hn]
    funext j
    have he : visit (L + 1) j = visit (L + 1) i ↔ j = i := (visit_injective _).eq_iff
    simp [z, ig_e, he, target, localTarget, ig_tg0]
  rw [hu] at h
  have h' := congrFun h j
  simp only [vecMul, dotProduct, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h'
  exact h'

def basis (f g F G : Poly n) (L : ℕ) : Matrix (Slots (L + 1)) (Fin n ⊕ Fin n) ℝ :=
  fun i => Sum.elim (stepRow f g F G (visit (L + 1) i)).1 (stepRow f g F G (visit (L + 1) i)).2

def diagonalEntry (f g : Poly n) (L : ℕ) (i : Slots (L + 1)) :=
  (sigmaSig n / stepSigma f g (visit (L + 1) i)) ^ 2

theorem visit_bound (hn : n = 2 ^ (L + 1)) (i : Slots (L + 1)) : visit (L + 1) i < 2 * n := by
  rw [hn, ← pow_succ']
  exact visit_lt _ _

theorem diagonal_pos (hk : KeyCond n f g F G) (hn : n = 2 ^ (L + 1)) (i : Slots (L + 1)) :
    0 < diagonalEntry f g L i :=
  pow_pos (div_pos (i2g_sigma_pos hk) (i2g_leafSigma_pos hk _ (visit_bound hn i))) _

def signingScale (n : ℕ) := (2 : ℝ) ^ 64 / (Spec.Tree.isigmaScale (Spec.Tree.treeDegree n) : ℝ)

theorem signingScale_pos (n : ℕ) : 0 < signingScale n := by
  unfold signingScale
  cases Spec.Tree.treeDegree n <;> norm_num [Spec.Tree.isigmaScale]

theorem rounded_diagonal (hk : KeyCond n f g F G) (hn : n = 2 ^ (L + 1)) (i : Slots (L + 1)) :
    widths (roundedWidth f g) n L i = signingScale n / Real.sqrt (diagonalEntry f g L i) := by
  have h := i2g_sigma_pos hk
  have hi := i2g_leafSigma_pos hk _ (visit_bound hn i)
  rw [widths_eq hn, roundedWidth_eq f g (by have := hk.deg; omega), diagonalEntry,
    Real.sqrt_sq (div_pos h hi).le]
  change signingScale n / sigmaSig n * stepSigma f g (visit (L + 1) i) = _
  field_simp

theorem coefficient_gram (hk : KeyCond n f g F G) (hn : n = 2 ^ (L + 1)) :
    let B := basis f g F G L
    let U := (ideal f g F G L).U
    B * Bᵀ = U * Matrix.diagonal (diagonalEntry f g L) * Uᵀ := by
  intro B U
  ext i j
  have h := ig_gs_gram (2 * n) (stepRow f g F G) (fun j => (sigmaSig n / stepSigma f g j) ^ 2)
    (ig_U f g F G) (ig_energy_rows hk L hn) _ _ (visit_bound hn i) (visit_bound hn j)
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.mul_diagonal]
  rw [Fintype.sum_sum_type]
  refine h.trans ?_
  let v := visit (L + 1)
  let w (m : ℕ) := (sigmaSig n / stepSigma f g m) ^ 2 *
    (ig_U f g F G (v i) m * ig_U f g F G (v j) m)
  have hw := sum_visit (L + 1) w
  rw [show 2 ^ (L + 1 + 1) = 2 * n by rw [hn, pow_succ']] at hw
  refine hw.symm.trans ?_
  apply Finset.sum_congr rfl
  intro a _
  simp only [w, U, v, entry hn, diagonalEntry]
  ring

end
end FalconQ64.Math.FullExpansion.Factor
