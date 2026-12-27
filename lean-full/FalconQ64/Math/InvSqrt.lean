/-
Appendix B.2 of the full manuscript, check80.py::check_divisions.
The signed floor errors allow a separate test of each endpoint of the
error interval. The first four bounds are inputs to the next step and
the last is the error before the normalization factor is included.
Math/InvSqrtStep.lean applies these rational tests to the word operations
in Spec.InvSqrt. The earlier absolute-error recurrence is retained for
compatibility.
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

/-- The seed, three intermediate limits and final limit of Appendix B.2. -/
def signedChain : Fin 5 → ℚ
  | 0 => 1 / 25
  | 1 => 1 / 400
  | 2 => 3 / 2 ^ 18
  | 3 => 1 / 2 ^ 32
  | 4 => 7 * u

/-- The lower endpoint uses the quadratic error and the last floor.
The upper endpoint uses only the two floors in the squared product.
Equality in the last test is allowed because that endpoint is strict. -/
theorem signedChain_step : ∀ j : Fin 4,
    signedChain j.castSucc ≤ 1 / 16 ∧
    49 / 32 * signedChain j.castSucc ^ 2 + 3 * u < signedChain j.succ ∧
    7 * u ≤ signedChain j.succ := by
  decide +kernel

/-- The two rational tests for rounding the normalized diagonal and
composing that relative error with the four Newton updates. -/
theorem leaf_normalization_tests :
    1 < (1 + 2 * u) ^ 2 * (1 - 2 * u) ∧
    (1 + 7 * u) * (1 + 2 * u) - 1 < 10 * u := by
  decide +kernel

/-! ### Earlier absolute-error recurrence -/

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
updates from `1/25 + 3u` end below `10.39u`. -/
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
