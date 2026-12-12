/-
Center error, part 2: the error circuit of Theorem `thm:online-majorant`.

Paper: `center_error.tex`, proof of `thm:online-majorant`:
  "Multiply the absolute rounding terms by an auxiliary coordinate x₀, set to one at the end.
   Every bound in the recurrence now uses only nonnegative scalings, sums and Euclidean norms.
   For each expression F majorize F² by a diagonal quadratic form with nonnegative coefficients
   and let w_F² be their sum. A Euclidean norm adds the two forms. For ordinary addition use
   (F+G)² ≤ (w_F+w_G)(F²/w_F + G²/w_G), dropping zero terms."
`online.tex` §"Numerical evaluation of the quadratic coefficients"
(`sec:quadratic-proof`): the pair `p_F = (b_F, Σ_i a_{Fi})/w_F`; the absolute
coordinate has pair `(1,0)`, the residual energy of a subtree with `m` leaves `(0, √m)`; a
nonnegative scale multiplies the pair; addition adds pairs; the Euclidean norm gives
`(w_F p_F + w_G p_G)/hyp(w_F, w_G)` (zero if both weights vanish); final pair `(p₀, p₁)` gives
intercept `(p₀+p₁)p₀` and trace `(p₀+p₁)p₁`.
Python: `checks/kernels/check_center.py` (`Weights`: `absolute`, `residual`,
`scaled`, `+`, `hypot`), used by `checks/kernels/transfer.py::centers`.

Coordinates: `x : Fin (m+1) → ℝ`, `x 0` the auxiliary absolute coordinate, `x (i+1)` the
standardized residuals. A coordinate enters through its absolute value.

This file contains definitions only.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Fin

namespace FalconQ64.Spec.ErrorCircuit

/-- Expressions built from the coordinates by scaling, addition and the Euclidean norm `hyp`. -/
inductive Expr (m : ℕ) : Type where
  | coord : Fin (m + 1) → Expr m
  | scale : ℝ → Expr m → Expr m
  | add : Expr m → Expr m → Expr m
  | hyp : Expr m → Expr m → Expr m

namespace Expr

variable {m : ℕ}

/-- Only nonnegative scalings occur. -/
def WF : Expr m → Prop
  | coord _ => True
  | scale c e => 0 ≤ c ∧ WF e
  | add e f => WF e ∧ WF f
  | hyp e f => WF e ∧ WF f

/-- Value at the coordinates `x` (coordinates enter through `|x i|`). -/
noncomputable def eval (x : Fin (m + 1) → ℝ) : Expr m → ℝ
  | coord i => |x i|
  | scale c e => c * eval x e
  | add e f => eval x e + eval x f
  | hyp e f => Real.sqrt (eval x e ^ 2 + eval x f ^ 2)

/-- The weight `w_F` (square root of the sum of the quadratic coefficients). -/
noncomputable def weight : Expr m → ℝ
  | coord _ => 1
  | scale c e => c * weight e
  | add e f => weight e + weight f
  | hyp e f => Real.sqrt (weight e ^ 2 + weight f ^ 2)

/-- The diagonal quadratic majorant: coefficient of `x j ²` in the bound on `F²`. -/
noncomputable def quad : Expr m → Fin (m + 1) → ℝ
  | coord i => fun j => if j = i then 1 else 0
  | scale c e => fun j => c ^ 2 * quad e j
  | add e f => fun j =>
      if weight e = 0 then quad f j
      else if weight f = 0 then quad e j
      else (weight e + weight f) * (quad e j / weight e + quad f j / weight f)
  | hyp e f => fun j => quad e j + quad f j

/-- Coefficient of `x₀²` (the intercept `b_F`). -/
noncomputable def intercept (e : Expr m) : ℝ := quad e 0

/-- Sum of the residual coefficients `Σ_{i ≥ 1} a_{Fi}`. -/
noncomputable def trace (e : Expr m) : ℝ := ∑ i : Fin m, quad e i.succ

end Expr

/-! ### The pair algebra of `sec:quadratic-proof` -/

/-- Pair `(absolute, residual)`; its weight is the sum of the entries. -/
abbrev Pair := ℝ × ℝ

namespace Pair

/-- Weight of a pair: `w = p₀ + p₁`. -/
def weight (p : Pair) : ℝ := p.1 + p.2

/-- Nonnegative scaling. -/
def scale (c : ℝ) (p : Pair) : Pair := (c * p.1, c * p.2)

/-- Ordinary addition. -/
def add (p q : Pair) : Pair := (p.1 + q.1, p.2 + q.2)

/-- Euclidean norm: `(w_p p + w_q q)/hyp(w_p, w_q)`, zero if both weights vanish. -/
noncomputable def hyp (p q : Pair) : Pair :=
  let l := Real.sqrt (weight p ^ 2 + weight q ^ 2)
  if l = 0 then (0, 0) else ((weight p * p.1 + weight q * q.1) / l, (weight p * p.2 + weight q * q.2) / l)

/-- The absolute coordinate `x₀`. -/
def absolute : Pair := (1, 0)

/-- Residual energy of `k` residual coordinates: `(0, √k)`. -/
noncomputable def energy (k : ℕ) : Pair := (0, Real.sqrt k)

/-- Intercept `(p₀+p₁)p₀`. -/
def intercept (p : Pair) : ℝ := weight p * p.1

/-- Trace `(p₀+p₁)p₁`. -/
def trace (p : Pair) : ℝ := weight p * p.2

end Pair

namespace Expr

variable {m : ℕ}

/-- The pair of an expression, computed by the pair algebra. -/
noncomputable def pair : Expr m → Pair
  | coord i => if i = 0 then Pair.absolute else (0, 1)
  | scale c e => Pair.scale c (pair e)
  | add e f => Pair.add (pair e) (pair f)
  | hyp e f => Pair.hyp (pair e) (pair f)

/-- `hyp` of a list of expressions (zero for the empty list, as `scale 0 x₀`). -/
noncomputable def hypList : List (Expr m) → Expr m
  | [] => scale 0 (coord 0)
  | [e] => e
  | e :: es => hyp e (hypList es)

/-- Residual energy `(Σ_{i ∈ s} x_i²)^{1/2}` of a list of residual coordinates. -/
noncomputable def energy (s : List (Fin m)) : Expr m := hypList (s.map fun i => coord i.succ)

end Expr

end FalconQ64.Spec.ErrorCircuit
