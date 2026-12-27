/-
Appendix D.2–3. Row-vector convention. A factor records both matrices
and proves both inverse equations. This avoids any convention for the
inverse of a singular matrix. The two blocks are in visitation order.
-/
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Factor

open Matrix

noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

structure UnitFactor (I : Type) [Fintype I] [DecidableEq I] where
  U : Matrix I I ℝ
  V : Matrix I I ℝ
  left : V * U = 1
  right : U * V = 1

def leaf (I : Type) [Fintype I] [DecidableEq I] : UnitFactor I :=
  ⟨1, 1, one_mul _, one_mul _⟩

def node (r : UnitFactor I) (l : UnitFactor J) (C : Matrix I J ℝ) : UnitFactor (I ⊕ J) where
  U := fromBlocks r.U (C * l.U) 0 l.U
  V := fromBlocks r.V (-(r.V * C)) 0 l.V
  left := by
    rw [fromBlocks_multiply]
    simp [r.left, l.left, Matrix.mul_assoc]
  right := by
    rw [fromBlocks_multiply]
    simp [r.right, l.right, show r.U * (r.V * C) = C by
        rw [← Matrix.mul_assoc, r.right, Matrix.one_mul],
      show C * l.U * l.V = C by rw [Matrix.mul_assoc, l.right, Matrix.mul_one]]

theorem node_factor (r : UnitFactor I) (l : UnitFactor J) (C : Matrix I J ℝ) :
    (node r l C).U = fromBlocks 1 C 0 1 * fromBlocks r.U 0 0 l.U := by
  rw [fromBlocks_multiply]
  simp [node]

theorem row (r : UnitFactor I) (l : UnitFactor J) (C : Matrix I J ℝ) (x : I → ℝ) (y : J → ℝ) :
    Sum.elim x y ᵥ* (node r l C).U =
      Sum.elim (x ᵥ* r.U) ((y + x ᵥ* C) ᵥ* l.U) := by
  rw [node_factor, ← vecMul_vecMul, vecMul_fromBlocks, vecMul_fromBlocks]
  simp [Function.comp_def, add_comm]
  rfl

def D (a b : UnitFactor I) : Matrix I I ℝ := b.V * a.U - 1

@[simp] theorem D_self (a : UnitFactor I) : D a a = 0 := by
  rw [D, a.left, sub_self]

theorem one_add_D (a b : UnitFactor I) : 1 + D a b = b.V * a.U := by
  unfold D; abel

theorem displacement (a b : UnitFactor I) (x : I → ℝ) :
    (x ᵥ* b.U) ᵥ* D a b = x ᵥ* a.U - x ᵥ* b.U := by
  rw [D, vecMul_sub, vecMul_one, ← vecMul_vecMul, vecMul_vecMul x b.U, b.right, vecMul_one]

/-- Exact unscaled matrix identity for the triangular-factor perturbation. -/
theorem recurrence (r r' : UnitFactor I) (l l' : UnitFactor J) (C C' : Matrix I J ℝ) :
    D (node r l C) (node r' l' C') =
      fromBlocks (D r r') (r'.V * (C - C') * l.U) 0 (D l l') := by
  unfold D
  change fromBlocks _ _ _ _ * fromBlocks _ _ _ _ - 1 = _
  rw [fromBlocks_multiply]
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.one_apply, sub_eq_add_neg]

/-- Factoring out the right child's relative error leaves the ideal
map whose operator norm is w_v in the manuscript. -/
theorem upper_right (r r' : UnitFactor I) (l : UnitFactor J) (E : Matrix I J ℝ) :
    r'.V * E * l.U = (1 + D r r') * (r.V * E * l.U) := by
  rw [one_add_D]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc r'.V r.U r.V, r.right, mul_one]

/-- Exact displacement decomposition with an additional traversal
rounding residual. -/
theorem decomposition (a b : UnitFactor I) (x e residual : I → ℝ)
    (h : x ᵥ* b.U = e + residual) :
    x ᵥ* a.U - e = e ᵥ* D a b + residual ᵥ* (1 + D a b) := by
  have he := displacement a b x
  rw [h, add_vecMul] at he
  rw [vecMul_add, vecMul_one]
  calc
    _ = (x ᵥ* a.U - (e + residual)) + residual := by abel
    _ = _ := by rw [← he]; abel

end
end FalconQ64.Math.FullExpansion.Factor
