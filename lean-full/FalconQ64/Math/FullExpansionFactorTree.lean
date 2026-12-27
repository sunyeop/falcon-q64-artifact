/-
The matrix C at a node is obtained by conjugating multiplication
by the signed complex coefficients with the actual merge and split.
The triangular factor acts on exactly the center shift of the walk.
-/
import FalconQ64.Math.FullExpansionFactorCoordinates

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Factor

open Matrix
open FalconQ64.Spec.Walk
open FalconQ64.Math.StoredTreeGain

noncomputable section

abbrev Weights := ℕ → ℝ × ℝ
abbrev Family := ℕ → ℕ → ℕ → Weights

def correctionMap (k : ℕ) (w : Weights) : Row k →ₗ[ℝ] Row k where
  toFun x := coefficients k (slotMul (2 ^ (k + 2)) w (spectrum k x))
  map_add' x y := by
    rw [spectrum_add, ← coefficients_add]
    congr 1
    funext i
    simp only [slotMul, cmul, Pi.add_apply]
    split <;> ring
  map_smul' a x := by
    rw [RingHom.id_apply, spectrum_smul, ← coefficients_smul]
    congr 1
    funext i
    simp only [slotMul, cmul, Pi.smul_apply, smul_eq_mul]
    split <;> ring

def correction (k : ℕ) (w : Weights) : Matrix (Slots k) (Slots k) ℝ :=
  (correctionMap k w).toMatrixRight'

theorem correction_row (k : ℕ) (w : Weights) (x : Row k) :
    x ᵥ* correction k w = coefficients k (slotMul (2 ^ (k + 2)) w (spectrum k x)) :=
  congrArg (fun f : Row k →ₗ[ℝ] Row k => f x) (LinearMap.toMatrixRight'.symm_apply_apply (correctionMap k w))

theorem correction_mul (k : ℕ) (w : Weights) (x : Signal) :
    coefficients k x ᵥ* correction k w = coefficients k (slotMul (2 ^ (k + 2)) w x) := by
  rw [correction_row]
  apply coefficients_congr
  intro i hi
  have h := spectrum_coefficients k x
  unfold slotMul
  rw [sg_pow_quarter]
  dsimp only
  split
  · rw [h i hi, h (2 ^ k + i) (by rw [pow_succ]; omega)]
  · rw [h (i - 2 ^ k) (by omega), h i hi]

def diff (a b : Weights) : Weights := fun j => ((a j).1 - (b j).1, (a j).2 - (b j).2)

theorem correction_sub (k : ℕ) (a b : Weights) :
    correction k a - correction k b = correction k (diff a b) := by
  apply Matrix.ext_iff_vecMul.mpr
  intro x
  rw [vecMul_sub, correction_row, correction_row, correction_row]
  rw [sub_eq_iff_eq_add, ← coefficients_add]
  congr 1
  funext i
  simp only [Pi.add_apply, slotMul, diff, cmul]
  split <;> ring

def cor (M : Family) (m d p : ℕ) (x : Signal) := slotMul m (M m d p) x

def tree (M : Family) (b : Bool) : (k : ℕ) → ℕ → ℕ → UnitFactor (Slots k)
  | 0 => fun _ _ => leaf (Slots 0)
  | k + 1 => fun d p => node (tree M b k (d + 1) (2 * p + 1))
    (tree M b k (d + 1) (2 * p)) (correction k (effW M b k d p))

theorem internal (M : Family) (b : Bool) (k d p : ℕ) :
    tree M b (k + 1) d p = node (tree M b k (d + 1) (2 * p + 1))
      (tree M b k (d + 1) (2 * p)) (correction k (effW M b k d p)) := rfl

/-- Finite row action gives the shift computed in the existing
proof of Theorem 3, with arbitrary input and arbitrary multipliers. -/
theorem action (M : Family) (b : Bool) (k : ℕ) :
    ∀ d p (x : Signal), coefficients k x ᵥ* (tree M b k d p).U =
      fun i => shiftF (cor M) b k d p x (visit k i) := by
  induction k with
  | zero =>
    intro d p x
    change coefficients 0 x ᵥ* (1 : Matrix (Slots 0) (Slots 0) ℝ) = _
    rw [vecMul_one]
    funext i
    change Fin 2 at i
    fin_cases i <;> rfl
  | succ k ih =>
    intro d p x
    let a := (exSplit (2 ^ (k + 2)) x).1
    let z := (exSplit (2 ^ (k + 2)) x).2
    let E := effW M b k d p
    change Sum.elim (coefficients k z) (coefficients k a) ᵥ*
      (node (tree M b k (d + 1) (2 * p + 1)) (tree M b k (d + 1) (2 * p)) (correction k E)).U = _
    rw [row, correction_mul, ← coefficients_add, ih, ih]
    have he : a + slotMul (2 ^ (k + 2)) E z = evenIn (cor M) b k d p x :=
      (sg_evenIn_eq M b k d p x).symm
    rw [he]
    funext i
    change Slots k ⊕ Slots k at i
    cases i with
    | inl i =>
      change _ = shiftF _ _ (k + 1) _ _ _ (visit k i)
      rw [shiftF_succ, ite_eq_left (visit_lt k i)]
      rfl
    | inr i =>
      change _ = shiftF _ _ (k + 1) _ _ _ (2 ^ (k + 1) + visit k i)
      rw [shiftF_succ, ite_eq_right (by omega), Nat.add_sub_cancel_left]
      rfl

def scales (σ : ℕ → ℝ) (n : ℕ) (b : Bool) (k p : ℕ) : Row k :=
  fun i => σ (slotF n b k p (visit k i))

theorem scales_node (σ : ℕ → ℝ) (n : ℕ) (b : Bool) (k p : ℕ) :
    scales σ n b (k + 1) p = Sum.elim (scales σ n b k (2 * p + 1)) (scales σ n b k (2 * p)) := by
  funext i
  change Slots k ⊕ Slots k at i
  cases i with
  | inl i =>
    change σ (slotF n b (k + 1) p (visit k i)) = _
    rw [slotF, ite_eq_left (visit_lt k i)]
    rfl
  | inr i =>
    change σ (slotF n b (k + 1) p (2 ^ (k + 1) + visit k i)) = _
    rw [slotF, ite_eq_right (by omega), Nat.add_sub_cancel_left]
    rfl

theorem length_action (M : Family) (σ : ℕ → ℝ) (n : ℕ) (b : Bool) (k d p : ℕ) (x : Signal) :
    length (scales σ n b k p) (coefficients k x ᵥ* (tree M b k d p).U) ^ 2 =
      shiftEn σ (cor M) n b k d p x := by
  rw [length_sq, action]
  exact sum_visit k (fun j => (shiftF (cor M) b k d p x j / σ (slotF n b k p j)) ^ 2)

end
end FalconQ64.Math.FullExpansion.Factor
