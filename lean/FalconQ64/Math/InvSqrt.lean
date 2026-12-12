/-
Four inverse-square-root updates at a leaf.
Paper: `primitive.tex` §`app:paired-widths`: from an initial error below
`1/25 + 3u` the recurrence `b' = (3b² + b³)/2 + 10u` gives less than `11u`
after four updates (`u = 2^-64`); the paper prints `|r| < 10.39u < 11u`
(`four_updates_sharp`).

This file is the numerical chain only. The one-step theorem for the actual floor
arithmetic is `Math.one_step` in `Math/InvSqrtStep.lean`.
Python counterpart: `checks/kernels/rounded_transfer.py::leaf_newton_bound`.
Rust: `preparation::strict_tree::rounded_leaf_isigmas` (its update loop).
-/
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Defs

namespace FalconQ64.Math

/-- One unit of the last place, `2^-64`. -/
def u : ℚ := 1 / 2 ^ 64

/-- Error recurrence of an update, including its rounding. -/
def newtonBound (b : ℚ) : ℚ := (3 * b ^ 2 + b ^ 3) / 2 + 10 * u

/-- Five upper bounds, from the initial error to the error after four updates. -/
def chain : Fin 5 → ℚ
  | 0 => 1 / 25 + 3 * u
  | 1 => 24321 / 10000000
  | 2 => 111 / 12500000
  | 3 => 1183 / 10000000000000
  | 4 => 1039 / 100 * u

theorem chain_step : ∀ j : Fin 4, 0 ≤ chain j.castSucc ∧ chain j.castSucc < 1 / 16 ∧
    newtonBound (chain j.castSucc) < chain j.succ := by
  intro j
  match j with
  | 0 =>
    show 0 ≤ (1 / 25 + 3 * u : ℚ) ∧ (1 / 25 + 3 * u : ℚ) < 1 / 16 ∧
      newtonBound (1 / 25 + 3 * u) < 24321 / 10000000
    unfold newtonBound u; norm_num
  | 1 =>
    show 0 ≤ (24321 / 10000000 : ℚ) ∧ (24321 / 10000000 : ℚ) < 1 / 16 ∧
      newtonBound (24321 / 10000000) < 111 / 12500000
    unfold newtonBound u; norm_num
  | 2 =>
    show 0 ≤ (111 / 12500000 : ℚ) ∧ (111 / 12500000 : ℚ) < 1 / 16 ∧
      newtonBound (111 / 12500000) < 1183 / 10000000000000
    unfold newtonBound u; norm_num
  | 3 =>
    show 0 ≤ (1183 / 10000000000000 : ℚ) ∧ (1183 / 10000000000000 : ℚ) < 1 / 16 ∧
      newtonBound (1183 / 10000000000000) < 1039 / 100 * u
    unfold newtonBound u; norm_num

theorem newtonBound_mono {a b : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) : newtonBound a ≤ newtonBound b := by
  have hb : 0 ≤ b := le_trans ha hab
  have h2 : a * a ≤ b * b := mul_le_mul hab hab ha hb
  have h3 : a * a * a ≤ b * b * b :=
    mul_le_mul h2 hab ha (mul_nonneg hb hb)
  unfold newtonBound
  have e2a : a ^ 2 = a * a := by ring
  have e2b : b ^ 2 = b * b := by ring
  have e3a : a ^ 3 = a * a * a := by ring
  have e3b : b ^ 3 = b * b * b := by ring
  rw [e2a, e2b, e3a, e3b]
  linarith

/-- If every update maps an error bound `b ≤ 1/16` to `newtonBound b`, four
updates from `1/25 + 3u` end below `10.39u` (the value printed in the paper). -/
theorem four_updates_sharp (err : ℕ → ℚ) (h0 : |err 0| ≤ 1 / 25 + 3 * u)
    (step : ∀ j b, |err j| ≤ b → b ≤ 1 / 16 → |err (j + 1)| ≤ newtonBound b) :
    |err 4| < 1039 / 100 * u := by
  have s0 := chain_step 0
  have s1 := chain_step 1
  have s2 := chain_step 2
  have s3 := chain_step 3
  change 0 ≤ (1 / 25 + 3 * u : ℚ) ∧ (1 / 25 + 3 * u : ℚ) < 1 / 16 ∧
      newtonBound (1 / 25 + 3 * u) < 24321 / 10000000 at s0
  change 0 ≤ (24321 / 10000000 : ℚ) ∧ (24321 / 10000000 : ℚ) < 1 / 16 ∧
      newtonBound (24321 / 10000000) < 111 / 12500000 at s1
  change 0 ≤ (111 / 12500000 : ℚ) ∧ (111 / 12500000 : ℚ) < 1 / 16 ∧
      newtonBound (111 / 12500000) < 1183 / 10000000000000 at s2
  change 0 ≤ (1183 / 10000000000000 : ℚ) ∧ (1183 / 10000000000000 : ℚ) < 1 / 16 ∧
      newtonBound (1183 / 10000000000000) < 1039 / 100 * u at s3
  have e1 : |err 1| ≤ 24321 / 10000000 :=
    le_trans (step 0 _ h0 s0.2.1.le) s0.2.2.le
  have e2 : |err 2| ≤ 111 / 12500000 :=
    le_trans (step 1 _ e1 s1.2.1.le) s1.2.2.le
  have e3 : |err 3| ≤ 1183 / 10000000000000 :=
    le_trans (step 2 _ e2 s2.2.1.le) s2.2.2.le
  exact lt_of_le_of_lt (step 3 _ e3 s3.2.1.le) s3.2.2

end FalconQ64.Math
