/-
Appendix A.5.  The exact floor and ceiling of the leaf limits give a
half-word margin on both sides of the ideal inverse-width interval.
-/
import FalconQ64.Spec.Tree
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Precision
noncomputable section

open FalconQ64.Spec
open FalconQ64.Spec.Tree (treeDegree isigmaScale)

variable {n : ℕ}

private theorem rounded_bounds (w lo hi : ℕ) (hw : 0 < (w : ℝ)) (hl : lo ≠ 0)
    (hh : 2 ≤ hi)
    (h1 : ((lo : ℝ) + 1/2) ^ 2 * 16823 ≤ ((w : ℝ) * 12289) ^ 2)
    (h2 : ((w : ℝ) * 12289) ^ 2 < ((lo : ℝ) + 3/2) ^ 2 * 16823)
    (h3 : ((hi : ℝ) - 3/2) ^ 2 < (w : ℝ) ^ 2 * 16823)
    (h4 : (w : ℝ) ^ 2 * 16823 ≤ ((hi : ℝ) - 1/2) ^ 2) :
    ⌊(w : ℝ) * 12289 / Real.sqrt 16823 - 1/2⌋₊ = lo ∧
      ⌈(w : ℝ) * Real.sqrt 16823 + 1/2⌉₊ = hi := by
  have hp : 0 < Real.sqrt 16823 := by positivity
  have he : Real.sqrt 16823 ^ 2 = 16823 := Real.sq_sqrt (by norm_num)
  have hz : (2 : ℝ) ≤ hi := by exact_mod_cast hh
  rw [Nat.floor_eq_iff' hl, Nat.ceil_eq_iff (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [le_sub_iff_add_le, le_div_iff₀ hp, ← sq_le_sq₀ (by positivity) (by positivity), mul_pow, he]
    exact h1
  · rw [sub_lt_iff_lt_add, show (lo : ℝ) + 1 + 1 / 2 = lo + 3 / 2 by ring, div_lt_iff₀ hp,
      ← sq_lt_sq₀ (by positivity) (by positivity), mul_pow ((lo : ℝ) + 3/2), he]
    exact h2
  · have h : (hi : ℝ) - 3/2 < w * Real.sqrt 16823 := by
      rw [← sq_lt_sq₀ (by linarith) (by positivity), mul_pow, he]
      exact h3
    linarith
  · rw [← le_sub_iff_add_le, ← sq_le_sq₀ (by positivity) (by linarith), mul_pow, he]
    exact h4

theorem endpoints (hn : n = 512 ∨ n = 1024) :
    ⌊(isigmaScale (treeDegree n) : ℝ) * 12289 / Real.sqrt 16823 - 1/2⌋₊ =
      (isigmaBounds (treeDegree n)).1 ∧
    ⌈(isigmaScale (treeDegree n) : ℝ) * Real.sqrt 16823 + 1/2⌉₊ =
      (isigmaBounds (treeDegree n)).2 := by
  rcases hn with rfl | rfl <;> apply rounded_bounds <;> norm_num [isigmaScale, treeDegree, isigmaBounds]

/-- Both boundaries are at least half a word outside the ideal range.
All quantities in this statement are in integer word units. -/
theorem endpoint_margin (hn : n = 512 ∨ n = 1024) :
    ((isigmaBounds (treeDegree n)).1 : ℝ) + 1 / 2 ≤
      isigmaScale (treeDegree n) * 12289 / Real.sqrt 16823 ∧
    (isigmaScale (treeDegree n) : ℝ) * Real.sqrt 16823 + 1 / 2 ≤
      (isigmaBounds (treeDegree n)).2 := by
  obtain ⟨hlo, hhi⟩ := endpoints hn
  have hl : (isigmaBounds (treeDegree n)).1 ≠ 0 := by
    rcases hn with rfl | rfl <;> norm_num [isigmaBounds, treeDegree]
  refine ⟨le_sub_iff_add_le.mp ((Nat.floor_eq_iff' hl).mp hlo).1, ?_⟩
  rw [← hhi]
  exact Nat.le_ceil _

/-- A single statement covers both direct and mirror inverse widths
at the rounded signing scale. -/
theorem ideal_word_margin (hn : n = 512 ∨ n = 1024) {T : ℝ}
    (hlo : (isigmaScale (treeDegree n) : ℝ) * 12289 / Real.sqrt 16823 ≤ T)
    (hhi : T ≤ (isigmaScale (treeDegree n) : ℝ) * Real.sqrt 16823) :
    ((isigmaBounds (treeDegree n)).1 : ℝ) + 1 / 2 ≤ T ∧
    T + 1 / 2 ≤ (isigmaBounds (treeDegree n)).2 := by
  obtain ⟨hl, hh⟩ := endpoint_margin hn
  exact ⟨hl.trans hlo, (add_le_add_left hhi _).trans hh⟩

end
end FalconQ64.Math.FullExpansion.Precision
