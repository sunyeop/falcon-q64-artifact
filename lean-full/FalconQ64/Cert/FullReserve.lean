/-
Full paper b4413e1, Appendix C.5. The exact excess over the fresh-word
estimate. One unit in row k of the integer table represents 1 / D^k.
The table is evaluated by the kernel, with no imported Python witness.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace FalconQ64.Cert.FullReserve

noncomputable def B : ℝ := 11 / 10
noncomputable def h : ℝ := 37 / 2 ^ 20
noncomputable def A (β : ℝ) : ℝ := 1 + (β - 1) * 6 / 2 ^ 81

/-- Relative excess after k further draws with r reserve words left. -/
noncomputable def E : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k + 1, 0 => B ^ (k + 1) - 1
  | k + 1, r + 1 => E k (r + 1) + h * E k r

@[simp] theorem E_zero (r : ℕ) : E 0 r = 0 := by rw [E]

theorem E_empty (k : ℕ) : E k 0 = B ^ k - 1 := by
  cases k <;> simp [E]

theorem E_step (k r : ℕ) :
    E (k+1) (r+1) = E k (r+1) + h * E k r := by rw [E]

theorem h_nonneg : 0 ≤ h := by norm_num [h]
theorem B_one : 1 ≤ B := by norm_num [B]

theorem E_nonneg (k r : ℕ) : 0 ≤ E k r := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    cases r with
    | zero => rw [E_empty]; exact sub_nonneg.mpr (one_le_pow₀ B_one)
    | succ r => rw [E_step]; exact add_nonneg (ih _) (mul_nonneg h_nonneg (ih _))

/-- Common denominator of B and h, and the two scaled numerators. -/
def D : Nat := 5 * 2 ^ 20
def b : Nat := 11 * 2 ^ 19
def w : Nat := 37 * 5
def num : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, 0 => b ^ (k + 1) - D ^ (k + 1)
  | k + 1, r + 1 => D * num k (r + 1) + w * num k r

theorem D_pos : 0 < (D : ℝ) := by norm_num [D]
theorem B_scaled : B * D = (b : ℝ) := by norm_num [B, D, b]
theorem h_scaled : h * D = (w : ℝ) := by norm_num [h, D, w]

/-- Exact representation of every entry, including the exhausted column. -/
theorem num_exact (k r : ℕ) : E k r * (D : ℝ)^k = num k r := by
  induction k generalizing r with
  | zero => simp [num]
  | succ k ih =>
    cases r with
    | zero =>
      have hdb : D ^ (k+1) ≤ b ^ (k+1) :=
        Nat.pow_le_pow_left (by decide : D ≤ b) _
      rw [E_empty, num, Nat.cast_sub hdb, Nat.cast_pow, Nat.cast_pow, sub_mul,
        one_mul, ← mul_pow, B_scaled]
    | succ r =>
      rw [E_step, num, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ← ih, ← ih,
        ← h_scaled, pow_succ]
      ring

set_option maxRecDepth 4096 in
theorem num_check : 2^81 * num 128 7 < 128 * 2679 * D^128 := by decide +kernel

theorem E_bound : E 128 7 < 128 * 2679 / 2 ^ 81 := by
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 81),
    ← mul_lt_mul_iff_left₀ (pow_pos D_pos 128)]
  rw [mul_comm (E 128 7), mul_assoc, num_exact]
  exact_mod_cast num_check

theorem A_one {β : ℝ} (hβ : 1 < β) : 1 ≤ A β := by unfold A; linarith

/-- The last line of the reserve induction. The request term is nonnegative. -/
theorem step_le {β : ℝ} (hβ : 1 < β) (k r : ℕ) :
    A β * (1 + E k (r+1)) + h * E k r ≤ A β * (1 + E (k+1) (r+1)) := by
  rw [E_step]
  nlinarith only [mul_le_mul_of_nonneg_right (A_one hβ) (mul_nonneg h_nonneg (E_nonneg k r))]

/-- Conversion of the moment estimate to nats, preserving the strict inequality. -/
theorem log_bound {β : ℝ} (hβ : 2680 ≤ β) :
    Real.log (A β ^ 128 * (1 + E 128 7)) / (β - 1) < 128 * (7 / 2^81) := by
  have hA : 0 < A β := zero_lt_one.trans_le (A_one (by linarith))
  have hE : 0 < 1 + E 128 7 := add_pos_of_pos_of_nonneg zero_lt_one (E_nonneg _ _)
  rw [div_lt_iff₀ (by linarith : 0 < β - 1), Real.log_mul (pow_pos hA _).ne' hE.ne',
    Real.log_pow]
  have ha := Real.log_le_sub_one_of_pos hA
  have he := Real.log_le_sub_one_of_pos hE
  have ea : A β - 1 = (β-1)*6/2^81 := by unfold A; ring
  rw [ea] at ha
  push_cast
  linarith only [ha, he, hβ, E_bound]

end FalconQ64.Cert.FullReserve
