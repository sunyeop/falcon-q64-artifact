/-
The two-sided spectral invariant of the ideal diagonal trees.
Paper: `implementation.tex` (`sec:implementation`: the mean bounds on `a_j` and `q²/a_j`,
preserved by arithmetic and harmonic means; §`sec:paired-tree` and Figure
`fig:paired-split`: the paired split `C = (x+y)/2`, `H = 2xy/(x+y)`, scaled reciprocals
`q²/x, q²/y` split into `q²/H, q²/C`); `preparation.tex` eq. `tree-diagonal-interval`
(`d_m^- = 2q²/(m S_*) ≤ d ≤ m S_*/2 = d_m^+`); `online.tex` §`sec:online-multiplier` (`U_h`,
`H_h`: with `s = S_*/q`, `h` entries and `y = d/q`, both `y` and `1/y` are at most
`U_h = t_h + √(t_h² − 1)`, `2t_h = h(s − 1/s) + 2/s`, and
`Σ y² ≤ H_h = h(2 − 1/s²) + h(s − 1/s) U_h`). `sRatio`, `tTop`, `uTop`, `hSum` live here, with
`twoSided_extremes` and `twoSided_square_sum` for every node; the root statements of
`Math/Spectrum.lean` are corollaries.
Rust: none (the ideal, unrounded tree; the represented tree is `Math/TreeNode.lean`).

Model: a node with `k` entries (degree `m = 2k`) is `d : Fin k → ℝ`; `TwoSided q S T d` says that
its entries are positive with mean of `d` at most `S` and mean of `q²/d` at most `T`. A split pairs
the adjacent entries `2j, 2j+1` (as the tree build of `strict_tree.rs` does) into the arithmetic and
the harmonic child. Means are written as sums: `(1/k) Σ d ≤ S` is `Σ d ≤ k S`.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

namespace FalconQ64.Math

open Finset

/-- The two-sided bound on a node with `k` entries: positive entries, mean of `d` at most `S`,
mean of `q²/d` at most `T`. -/
structure TwoSided (q S T : ℝ) {k : ℕ} (d : Fin k → ℝ) : Prop where
  pos : ∀ j, 0 < d j
  sum_le : ∑ j, d j ≤ k * S
  recip_sum_le : ∑ j, q ^ 2 / d j ≤ k * T

/-! ### Constants of `online.tex` §`sec:online-multiplier` -/

/-- `s = S_*/q`. -/
noncomputable def sRatio : ℝ := 16823 / 12289

/-- `t_h = (h(s − 1/s) + 2/s)/2`. -/
noncomputable def tTop (h : ℕ) : ℝ := ((h : ℝ) * (sRatio - 1 / sRatio) + 2 / sRatio) / 2

/-- `U_h = t_h + √(t_h² − 1)`: both `d/q` and `q/d` are at most `U_h` at a node with `h` entries. -/
noncomputable def uTop (h : ℕ) : ℝ := tTop h + Real.sqrt (tTop h ^ 2 - 1)

/-- `H_h = h(2 − 1/s²) + h(s − 1/s) U_h ≥ Σ_j (d_j/q)²`. -/
noncomputable def hSum (h : ℕ) : ℝ :=
  (h : ℝ) * (2 - 1 / sRatio ^ 2) + (h : ℝ) * (sRatio - 1 / sRatio) * uTop h

/-- `u = 2^-64` (definitionally `Math.Spectrum.u`; it lives here so that both
`Math/Spectrum.lean` and `Math/TreeError.lean` can use it without a cycle). -/
noncomputable def uT : ℝ := 1 / 2 ^ 64

/-- Outward bounds on the root relative diagonal error for the widened spectral domain. -/
noncomputable def etaRootBound (n : ℕ) : ℝ :=
  if n = 512 then 21196 / 10 ^ 20 else 47774 / 10 ^ 20

/-! ### Sums over pairs -/

theorem si_sum_range_pairs (e : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ range (2 * k), e i = ∑ j ∈ range k, (e (2 * j) + e (2 * j + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

/-! ### One split -/

/-- The harmonic mean is at most the arithmetic mean. -/
theorem harm_le_arith (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 2 * x * y / (x + y) ≤ (x + y) / 2 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x - y)]

theorem harm_le_arith_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * x * y / (x + y) ≤ (x + y) / 2 := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h | h
  · rw [← h]; simp
  · rw [div_le_iff₀ h]
    nlinarith [sq_nonneg (x - y)]

/-! ### Extremes and the square sum at every node (`online.tex` §`sec:online-multiplier`) -/

theorem sRatio_pos : 0 < sRatio := by unfold sRatio; norm_num

theorem tTop_pos (h : ℕ) : 0 < tTop h := by
  unfold tTop sRatio
  have : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have h1 : (0 : ℝ) < 16823 / 12289 - 1 / (16823 / 12289) := by norm_num
  have h2 : (0 : ℝ) < 2 / (16823 / 12289) := by norm_num
  have := mul_nonneg this h1.le
  linarith

theorem uTop_pos (h : ℕ) : 0 < uTop h := by
  unfold uTop
  have := tTop_pos h
  have := Real.sqrt_nonneg (tTop h ^ 2 - 1)
  linarith

/-- From `y + 1/y ≤ 2t` (with `y > 0`): `y ≤ t + √(t² − 1)`. -/
theorem si_le_of_add_inv_le (y t : ℝ) (hy : 0 < y) (h : y + 1 / y ≤ 2 * t) :
    y ≤ t + Real.sqrt (t ^ 2 - 1) := by
  have e : y * (y + 1 / y) = y ^ 2 + 1 := by field_simp
  have h1 : y ^ 2 + 1 ≤ 2 * t * y := by
    have := mul_le_mul_of_nonneg_left h hy.le
    rw [e] at this; linarith
  have h2 : (y - t) ^ 2 ≤ t ^ 2 - 1 := by nlinarith
  have h3 := Real.abs_le_sqrt h2
  linarith [le_abs_self (y - t)]

/-- Cauchy–Schwarz for the entries off one index: `(Σ_{i≠j} d_i)(Σ_{i≠j} q²/d_i) ≥ (k−1)² q²`. -/
theorem si_erase_cauchy {k : ℕ} (q : ℝ) (d : Fin k → ℝ) (hpos : ∀ i, 0 < d i) (j : Fin k) :
    (((k : ℝ) - 1) * q) ^ 2 ≤
      (∑ i ∈ univ.erase j, d i) * (∑ i ∈ univ.erase j, q ^ 2 / d i) := by
  have hc := sum_mul_sq_le_sq_mul_sq (univ.erase j) (fun i => Real.sqrt (d i))
    (fun i => q / Real.sqrt (d i))
  have e1 : ∀ i, Real.sqrt (d i) * (q / Real.sqrt (d i)) = q := fun i => by
    have := Real.sqrt_pos.2 (hpos i)
    field_simp
  have e2 : ∀ i, Real.sqrt (d i) ^ 2 = d i := fun i => Real.sq_sqrt (hpos i).le
  have e3 : ∀ i, (q / Real.sqrt (d i)) ^ 2 = q ^ 2 / d i := fun i => by
    rw [div_pow, e2]
  simp only [e1, e2, e3, sum_const, card_erase_of_mem (mem_univ j), card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hc
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (fun h => by subst h; exact j.elim0)
  rw [Nat.cast_sub hk] at hc
  push_cast at hc
  calc (((k : ℝ) - 1) * q) ^ 2 = ((k - 1 : ℝ) * q) ^ 2 := rfl
    _ ≤ _ := hc

/-- Every entry of a node with `k` entries satisfying
`TwoSided q S_* S_*` lies in `[q/U_k, q U_k]`. -/
theorem twoSided_extremes {k : ℕ} (d : Fin k → ℝ) (h : TwoSided 12289 16823 16823 d)
    (j : Fin k) : 12289 / uTop k ≤ d j ∧ d j ≤ 12289 * uTop k := by
  have hD := h.pos j
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (fun h => by subst h; exact j.elim0)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set D := d j with hDdef
  set A := ∑ i ∈ univ.erase j, d i
  set B := ∑ i ∈ univ.erase j, (12289 : ℝ) ^ 2 / d i
  have hA : A + D = ∑ i, d i := sum_erase_add _ _ (mem_univ j)
  have hB : B + 12289 ^ 2 / D = ∑ i, (12289 : ℝ) ^ 2 / d i :=
    sum_erase_add (f := fun i => (12289 : ℝ) ^ 2 / d i) _ (mem_univ j)
  have hA0 : 0 ≤ A := sum_nonneg (fun i _ => (h.pos i).le)
  have hB0 : 0 ≤ B := sum_nonneg (fun i _ => by have := h.pos i; positivity)
  have hCS := si_erase_cauchy 12289 d h.pos j
  have hs := h.sum_le
  have hr := h.recip_sum_le
  -- (kS − D)(kS − q²/D) ≥ AB ≥ (k−1)² q²
  have hP : (((k : ℝ) - 1) * 12289) ^ 2 ≤ (k * 16823 - D) * (k * 16823 - 12289 ^ 2 / D) := by
    have h1 : A ≤ k * 16823 - D := by linarith
    have h2 : B ≤ k * 16823 - 12289 ^ 2 / D := by linarith
    calc _ ≤ A * B := hCS
      _ ≤ _ := mul_le_mul h1 h2 hB0 (le_trans hA0 h1)
  -- hence D/q + q/D ≤ 2 t_k
  set E := D + 12289 ^ 2 / D with hE
  have hexp : (k * 16823 - D) * (k * 16823 - 12289 ^ 2 / D) =
      (k : ℝ) ^ 2 * 16823 ^ 2 - k * 16823 * E + 12289 ^ 2 := by
    rw [hE]; field_simp; try ring
  have hkE : (k : ℝ) * 16823 * E ≤ (k : ℝ) ^ 2 * 16823 ^ 2 - (k : ℝ) ^ 2 * 12289 ^ 2 +
      2 * k * 12289 ^ 2 := by
    rw [hexp] at hP; nlinarith
  have hsum : D / 12289 + 1 / (D / 12289) ≤ 2 * tTop k := by
    have e : D / 12289 + 1 / (D / 12289) = E / 12289 := by rw [hE]; field_simp; try ring
    rw [e]
    unfold tTop sRatio
    have hk0 : (0 : ℝ) < k := by linarith
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 12289)]
    have : E ≤ k * 16823 - k * 12289 ^ 2 / 16823 + 2 * 12289 ^ 2 / 16823 := by
      rw [← mul_le_mul_iff_of_pos_left (by positivity : (0 : ℝ) < k * 16823)]
      have : (k : ℝ) * 16823 * (k * 16823 - k * 12289 ^ 2 / 16823 + 2 * 12289 ^ 2 / 16823) =
          (k : ℝ) ^ 2 * 16823 ^ 2 - (k : ℝ) ^ 2 * 12289 ^ 2 + 2 * k * 12289 ^ 2 := by
        field_simp; try ring
      rw [this]; exact hkE
    have e2 : 2 * (((k : ℝ) * (16823 / 12289 - 1 / (16823 / 12289)) + 2 / (16823 / 12289)) / 2)
        * 12289 = k * 16823 - k * 12289 ^ 2 / 16823 + 2 * 12289 ^ 2 / 16823 := by
      field_simp; try ring
    rw [e2]; exact this
  have hy : 0 < D / 12289 := by positivity
  have hup := si_le_of_add_inv_le (D / 12289) (tTop k) hy hsum
  have hinv : 1 / (D / 12289) + 1 / (1 / (D / 12289)) ≤ 2 * tTop k := by
    rw [one_div_one_div]; linarith
  have hlo := si_le_of_add_inv_le (1 / (D / 12289)) (tTop k) (by positivity) hinv
  have hU := uTop_pos k
  unfold uTop at hU ⊢
  constructor
  · rw [div_le_iff₀ hU]
    have e : 1 / (D / 12289) = 12289 / D := by field_simp
    rw [e, div_le_iff₀ hD] at hlo
    linarith
  · have := mul_le_mul_of_nonneg_left hup (by norm_num : (0 : ℝ) ≤ 12289)
    have e : (12289 : ℝ) * (D / 12289) = D := by field_simp
    linarith

/-- `Σ (d_j/q)² ≤ H_k` at every node with `k` entries
satisfying `TwoSided q S_* S_*`. -/
theorem twoSided_square_sum {k : ℕ} (d : Fin k → ℝ) (h : TwoSided 12289 16823 16823 d) :
    ∑ j, (d j / 12289) ^ 2 ≤ hSum k := by
  set s := sRatio with hsdef
  have hs0 : 0 < s := sRatio_pos
  set U := uTop k
  have hU := uTop_pos k
  -- per-term: y² ≤ U (y − 2/s + 1/(s² y)) + (2/s) y − 1/s², with y = d/q ≤ U
  have term : ∀ j, (d j / 12289) ^ 2 ≤
      U * (d j / 12289 - 2 / s + (12289 ^ 2 / d j) / (s ^ 2 * 12289)) +
        2 / s * (d j / 12289) - 1 / s ^ 2 := by
    intro j
    have hd := h.pos j
    have hy : d j / 12289 ≤ U := by
      have := (twoSided_extremes d h j).2
      show d j / 12289 ≤ uTop k
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 12289)]
      linarith
    have e : d j / 12289 - 2 / s + (12289 ^ 2 / d j) / (s ^ 2 * 12289) =
        (d j / 12289 - 1 / s) ^ 2 / (d j / 12289) := by
      field_simp; try ring
    have e2 : (d j / 12289) ^ 2 = (d j / 12289 - 1 / s) ^ 2 + 2 / s * (d j / 12289) - 1 / s ^ 2 := by
      field_simp; try ring
    rw [e, e2]
    have hy0 : 0 < d j / 12289 := by positivity
    have : (d j / 12289 - 1 / s) ^ 2 ≤ U * ((d j / 12289 - 1 / s) ^ 2 / (d j / 12289)) := by
      rw [mul_div_assoc', le_div_iff₀ hy0]
      have := sq_nonneg (d j / 12289 - 1 / s)
      nlinarith
    linarith
  have hsum := sum_le_sum (fun j (_ : j ∈ univ) => term j)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_div, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hs1 := h.sum_le
  have hr1 := h.recip_sum_le
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  -- bound the two sums
  have b1 : U * ((∑ i, d i) / 12289) ≤ U * (k * s) := by
    apply mul_le_mul_of_nonneg_left _ hU.le
    rw [hsdef]; unfold sRatio
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 12289)]
    have : (k : ℝ) * (16823 / 12289) * 12289 = k * 16823 := by field_simp
    linarith
  have b2 : U * ((∑ i, (12289 : ℝ) ^ 2 / d i) / (s ^ 2 * 12289)) ≤ U * (k / s) := by
    apply mul_le_mul_of_nonneg_left _ hU.le
    rw [div_le_iff₀ (by positivity)]
    have : (k : ℝ) / s * (s ^ 2 * 12289) = k * 16823 := by
      rw [hsdef]; unfold sRatio; field_simp; try ring
    linarith
  have b3 : 2 / s * ((∑ i, d i) / 12289) ≤ 2 * k := by
    rw [hsdef]; unfold sRatio
    have : 2 / (16823 / 12289 : ℝ) * ((∑ i, d i) / 12289) = 2 * (∑ i, d i) / 16823 := by
      field_simp
    rw [this, div_le_iff₀ (by norm_num : (0 : ℝ) < 16823)]
    linarith
  have e1 : (k : ℝ) * 2 / s = k * (2 / s) := by ring
  have e2 : (k : ℝ) * 1 / s ^ 2 = k * (1 / s ^ 2) := by ring
  rw [e1, e2] at hsum
  change ∑ j, (d j / 12289) ^ 2 ≤ (k : ℝ) * (2 - 1 / s ^ 2) + k * (s - 1 / s) * U
  have expand : U * ((∑ i, d i) / 12289 - k * (2 / s) +
      (∑ i, (12289 : ℝ) ^ 2 / d i) / (s ^ 2 * 12289)) =
      U * ((∑ i, d i) / 12289) - U * (k * (2 / s)) +
        U * ((∑ i, (12289 : ℝ) ^ 2 / d i) / (s ^ 2 * 12289)) := by ring
  have fin : U * (k * s) - U * (k * (2 / s)) + U * (k / s) + 2 * k - k * (1 / s ^ 2) =
      (k : ℝ) * (2 - 1 / s ^ 2) + k * (s - 1 / s) * U := by
    field_simp; try ring
  linarith

end FalconQ64.Math
