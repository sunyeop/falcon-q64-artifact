/-
Center error, part 2: soundness of the error circuit as a quadratic majorant.

Paper: `center_error.tex`, proof of `thm:online-majorant`;
`online.tex` `sec:quadratic-proof`. Definitions in
`Spec/ErrorCircuit.lean`. Python: `checks/kernels/check_center.py::Weights`.

Content: for an expression `F` with nonnegative scalings,
* `F(x)² ≤ Σ_j q_F(j) x_j²` with `q_F ≥ 0` and `Σ_j q_F(j) = w_F²` (diagonal quadratic majorant);
* the pair algebra computes the coefficient of `x₀²` and the sum of the other coefficients:
  `q_F(0) = w_F p₀`, `Σ_{j≥1} q_F(j) = w_F p₁`, `w_F = p₀ + p₁`;
* at `x₀ = 1`: `F(x)² ≤ (p₀+p₁)p₀ + Σ_i a_i x_i²` with `a_i ≥ 0`, `Σ a_i = (p₀+p₁)p₁`, the `a_i`
  depending on `F` only.
Coordinates may repeat between subexpressions: neither `hyp` nor the addition rule needs
disjoint supports.
-/
import FalconQ64.Spec.ErrorCircuit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace FalconQ64.Math.ErrorCircuit

open FalconQ64.Spec.ErrorCircuit

variable {m : ℕ}

theorem sum_div' {ι : Type*} (t : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ i ∈ t, f i) / c = ∑ i ∈ t, f i / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem weight_nonneg (e : Expr m) (h : e.WF) : 0 ≤ e.weight := by
  induction e with
  | coord i => simp [Expr.weight]
  | scale c e ih => exact mul_nonneg h.1 (ih h.2)
  | add e f ihe ihf => exact add_nonneg (ihe h.1) (ihf h.2)
  | hyp e f _ _ => exact Real.sqrt_nonneg _

theorem eval_nonneg (e : Expr m) (h : e.WF) (x : Fin (m + 1) → ℝ) : 0 ≤ e.eval x := by
  induction e with
  | coord i => exact abs_nonneg _
  | scale c e ih => exact mul_nonneg h.1 (ih h.2)
  | add e f ihe ihf => exact add_nonneg (ihe h.1) (ihf h.2)
  | hyp e f _ _ => exact Real.sqrt_nonneg _

theorem quad_nonneg (e : Expr m) (h : e.WF) (j : Fin (m + 1)) : 0 ≤ e.quad j := by
  induction e with
  | coord i => simp only [Expr.quad]; split_ifs <;> norm_num
  | scale c e ih => exact mul_nonneg (sq_nonneg c) (ih h.2)
  | add e f ihe ihf =>
    have we := weight_nonneg e h.1
    have wf := weight_nonneg f h.2
    simp only [Expr.quad]
    split_ifs
    · exact ihf h.2
    · exact ihe h.1
    · exact mul_nonneg (add_nonneg we wf)
        (add_nonneg (div_nonneg (ihe h.1) we) (div_nonneg (ihf h.2) wf))
  | hyp e f ihe ihf => exact add_nonneg (ihe h.1) (ihf h.2)

/-- `w_F² = Σ_j q_F(j)`. -/
theorem quad_sum (e : Expr m) (h : e.WF) : ∑ j, e.quad j = e.weight ^ 2 := by
  induction e with
  | coord i => simp [Expr.quad, Expr.weight]
  | scale c e ih =>
    simp only [Expr.quad, Expr.weight]
    rw [← Finset.mul_sum, ih h.2]; ring
  | add e f ihe ihf =>
    have we := weight_nonneg e h.1
    have wf := weight_nonneg f h.2
    simp only [Expr.quad, Expr.weight]
    by_cases h1 : e.weight = 0
    · simp only [h1, if_true]; rw [ihf h.2]; ring
    · by_cases h2 : f.weight = 0
      · simp only [h1, h2, if_true, if_false]; rw [ihe h.1]; ring
      · simp only [h1, h2, if_false]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← sum_div', ← sum_div',
          ihe h.1, ihf h.2]
        field_simp
  | hyp e f ihe ihf =>
    simp only [Expr.quad, Expr.weight]
    rw [Finset.sum_add_distrib, ihe h.1, ihf h.2, Real.sq_sqrt (by positivity)]

/-- Two-term Cauchy–Schwarz: `(E+F)² ≤ (a+b)(E²/a + F²/b)` for `a, b > 0`. -/
theorem add_sq_le {E F a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (E + F) ^ 2 ≤ (a + b) * (E ^ 2 / a + F ^ 2 / b) := by
  have key : (a + b) * (E ^ 2 / a + F ^ 2 / b) - (E + F) ^ 2 = (b * E - a * F) ^ 2 / (a * b) := by
    field_simp; ring
  have : 0 ≤ (b * E - a * F) ^ 2 / (a * b) := by positivity
  linarith

/-- An expression of weight zero vanishes. -/
theorem eval_eq_zero_of_weight (e : Expr m) (h : e.WF) (hw : e.weight = 0)
    (ih : ∀ x : Fin (m + 1) → ℝ, e.eval x ^ 2 ≤ ∑ j, e.quad j * x j ^ 2) (x : Fin (m + 1) → ℝ) :
    e.eval x = 0 := by
  have hq : ∀ j, e.quad j = 0 := by
    intro j
    have hs := quad_sum e h
    rw [hw] at hs
    have h0 : ∑ j, e.quad j = 0 := by rw [hs]; ring
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => quad_nonneg e h j)).1 h0 j (Finset.mem_univ _)
  have := ih x
  simp only [hq, zero_mul, Finset.sum_const_zero] at this
  have h0 := eval_nonneg e h x
  nlinarith

/-- Soundness of the diagonal quadratic majorant: `F(x)² ≤ Σ_j q_F(j) x_j²` for every `x`. -/
theorem eval_sq_le (e : Expr m) (h : e.WF) (x : Fin (m + 1) → ℝ) :
    e.eval x ^ 2 ≤ ∑ j, e.quad j * x j ^ 2 := by
  induction e generalizing x with
  | coord i =>
    simp only [Expr.eval, Expr.quad, sq_abs, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    exact le_rfl
  | scale c e ih =>
    simp only [Expr.eval, Expr.quad]
    rw [mul_pow]
    have : ∑ j, c ^ 2 * e.quad j * x j ^ 2 = c ^ 2 * ∑ j, e.quad j * x j ^ 2 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (ih h.2 x) (sq_nonneg c)
  | add e f ihe ihf =>
    have we := weight_nonneg e h.1
    have wf := weight_nonneg f h.2
    simp only [Expr.eval, Expr.quad]
    by_cases h1 : e.weight = 0
    · simp only [h1, if_true]
      rw [eval_eq_zero_of_weight e h.1 h1 (ihe h.1) x, zero_add]
      exact ihf h.2 x
    · by_cases h2 : f.weight = 0
      · simp only [h1, h2, if_true, if_false]
        rw [eval_eq_zero_of_weight f h.2 h2 (ihf h.2) x, add_zero]
        exact ihe h.1 x
      · simp only [h1, h2, if_false]
        have pe : 0 < e.weight := lt_of_le_of_ne we (Ne.symm h1)
        have pf : 0 < f.weight := lt_of_le_of_ne wf (Ne.symm h2)
        calc (e.eval x + f.eval x) ^ 2
            ≤ (e.weight + f.weight) * (e.eval x ^ 2 / e.weight + f.eval x ^ 2 / f.weight) :=
              add_sq_le pe pf
          _ ≤ (e.weight + f.weight) * ((∑ j, e.quad j * x j ^ 2) / e.weight +
                (∑ j, f.quad j * x j ^ 2) / f.weight) := by
              gcongr
              · exact ihe h.1 x
              · exact ihf h.2 x
          _ = ∑ j, (e.weight + f.weight) * (e.quad j / e.weight + f.quad j / f.weight) * x j ^ 2 := by
              rw [sum_div', sum_div', ← Finset.sum_add_distrib, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro j _; ring
  | hyp e f ihe ihf =>
    simp only [Expr.eval, Expr.quad]
    rw [Real.sq_sqrt (by positivity)]
    have : ∑ j, (e.quad j + f.quad j) * x j ^ 2 =
        ∑ j, e.quad j * x j ^ 2 + ∑ j, f.quad j * x j ^ 2 := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; ring
    rw [this]
    exact add_le_add (ihe h.1 x) (ihf h.2 x)

/-- `Pair.hyp` without the case split (division by zero is zero). -/
theorem pair_hyp_eq (p q : Pair) : Pair.hyp p q =
    ((Pair.weight p * p.1 + Pair.weight q * q.1) / Real.sqrt (Pair.weight p ^ 2 + Pair.weight q ^ 2),
     (Pair.weight p * p.2 + Pair.weight q * q.2) / Real.sqrt (Pair.weight p ^ 2 + Pair.weight q ^ 2)) := by
  unfold Pair.hyp
  dsimp only
  split_ifs with h
  · simp [h]
  · rfl

/-- The pair algebra computes the majorant: intercept `= w_F p₀`, trace `= w_F p₁`,
`w_F = p₀ + p₁`, and both entries are nonnegative. -/
theorem pair_spec (e : Expr m) (h : e.WF) :
    e.intercept = e.weight * e.pair.1 ∧ e.trace = e.weight * e.pair.2 ∧
      e.weight = Pair.weight e.pair ∧ 0 ≤ e.pair.1 ∧ 0 ≤ e.pair.2 := by
  induction e with
  | coord i =>
    simp only [Expr.intercept, Expr.trace, Expr.quad, Expr.weight, Expr.pair, Pair.weight]
    by_cases hi : i = 0
    · subst hi
      simp [Pair.absolute, Fin.succ_ne_zero]
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
      simp only [Fin.succ_ne_zero, if_false]
      refine ⟨by simp [Ne.symm (Fin.succ_ne_zero j)], ?_, by norm_num, le_rfl, by norm_num⟩
      simp [Fin.succ_inj]
  | scale c e ih =>
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih h.2
    simp only [Expr.intercept, Expr.trace, Expr.quad, Expr.weight, Expr.pair, Pair.scale,
      Pair.weight] at i1 i2 i3 ⊢
    refine ⟨?_, ?_, ?_, mul_nonneg h.1 i4, mul_nonneg h.1 i5⟩
    · rw [i1]; ring
    · rw [← Finset.mul_sum, i2]; ring
    · rw [i3]; ring
  | add e f ihe ihf =>
    obtain ⟨e1, e2, e3, e4, e5⟩ := ihe h.1
    obtain ⟨f1, f2, f3, f4, f5⟩ := ihf h.2
    have we := weight_nonneg e h.1
    have wf := weight_nonneg f h.2
    simp only [Expr.intercept, Expr.trace, Pair.weight] at e1 e2 e3 f1 f2 f3
    simp only [Expr.intercept, Expr.trace, Expr.quad, Expr.weight, Expr.pair, Pair.add, Pair.weight]
    refine ⟨?_, ?_, ?_, add_nonneg e4 f4, add_nonneg e5 f5⟩
    · by_cases h1 : e.weight = 0
      · have z1 : e.pair.1 = 0 := by linarith
        simp only [h1, if_true, z1]; rw [f1]; ring
      · by_cases h2 : f.weight = 0
        · have z1 : f.pair.1 = 0 := by linarith
          simp only [h1, h2, if_true, if_false, z1]; rw [e1]; ring
        · simp only [h1, h2, if_false]; rw [e1, f1]; field_simp
    · by_cases h1 : e.weight = 0
      · have z2 : e.pair.2 = 0 := by linarith
        simp only [h1, if_true, z2]; rw [f2]; ring
      · by_cases h2 : f.weight = 0
        · have z2 : f.pair.2 = 0 := by linarith
          simp only [h1, h2, if_true, if_false, z2]; rw [e2]; ring
        · simp only [h1, h2, if_false]
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← sum_div', ← sum_div', e2, f2]
          field_simp
    · rw [e3, f3]; ring
  | hyp e f ihe ihf =>
    obtain ⟨e1, e2, e3, e4, e5⟩ := ihe h.1
    obtain ⟨f1, f2, f3, f4, f5⟩ := ihf h.2
    have we := weight_nonneg e h.1
    have wf := weight_nonneg f h.2
    simp only [Expr.intercept, Expr.trace] at e1 e2 f1 f2
    simp only [Expr.intercept, Expr.trace, Expr.quad, Expr.weight, Expr.pair]
    rw [pair_hyp_eq, ← e3, ← f3]
    set l := Real.sqrt (e.weight ^ 2 + f.weight ^ 2) with hl
    have hl0 : 0 ≤ l := Real.sqrt_nonneg _
    have hll : l * l = e.weight ^ 2 + f.weight ^ 2 := Real.mul_self_sqrt (by positivity)
    by_cases hz : l = 0
    · have hw : e.weight = 0 ∧ f.weight = 0 := by
        constructor <;> nlinarith [sq_nonneg e.weight, sq_nonneg f.weight]
      obtain ⟨hwe, hwf⟩ := hw
      have : e.pair.1 = 0 ∧ e.pair.2 = 0 ∧ f.pair.1 = 0 ∧ f.pair.2 = 0 := by
        simp only [Pair.weight] at e3 f3
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      obtain ⟨a1, a2, a3, a4⟩ := this
      simp only [hz, hwe, hwf, a1, a2, a3, a4, div_zero, mul_zero, zero_mul, add_zero, Pair.weight]
      refine ⟨?_, ?_, ?_, le_rfl, le_rfl⟩
      · first | trivial | (rw [e1, f1, hwe, hwf]; ring)
      · first | trivial | (rw [Finset.sum_add_distrib, e2, f2, hwe, hwf]; ring)
      · first | trivial | (rw [hl, hwe, hwf]; norm_num)
    · have hlp : 0 < l := lt_of_le_of_ne hl0 (Ne.symm hz)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [e1, f1]; field_simp
      · rw [Finset.sum_add_distrib, e2, f2]; field_simp
      · simp only [Pair.weight]
        rw [eq_comm, ← add_div, div_eq_iff hz]
        simp only [Pair.weight] at e3 f3
        nlinarith
      · positivity
      · positivity

/-- The pair of a residual energy of `k` coordinates is `(0, √k)`. -/
theorem energy_pair (s : List (Fin m)) : (Expr.energy s).pair = Pair.energy s.length := by
  unfold Expr.energy
  induction s with
  | nil => simp [Expr.hypList, Expr.pair, Pair.scale, Pair.absolute, Pair.energy]
  | cons a t ih =>
    cases t with
    | nil => simp [Expr.hypList, Expr.pair, Pair.energy, Fin.succ_ne_zero]
    | cons b t' =>
      simp only [List.map_cons, Expr.hypList] at ih ⊢
      simp only [Expr.pair, ih, Fin.succ_ne_zero, if_false, pair_hyp_eq, Pair.energy, Pair.weight,
        List.length_cons]
      have hk : (0 : ℝ) ≤ ((t'.length + 1 : ℕ) : ℝ) := by positivity
      have e1 : Real.sqrt ((0 + 1 : ℝ) ^ 2 + (0 + Real.sqrt ((t'.length + 1 : ℕ) : ℝ)) ^ 2) =
          Real.sqrt ((t'.length + 1 + 1 : ℕ) : ℝ) := by
        congr 1; rw [zero_add, zero_add, Real.sq_sqrt hk]; push_cast; ring
      rw [e1]
      have hp : 0 < Real.sqrt ((t'.length + 1 + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
      refine Prod.ext ?_ ?_
      · simp
      · simp only
        rw [div_eq_iff hp.ne']
        simp only [zero_add, one_mul, Real.mul_self_sqrt hk]
        rw [Real.mul_self_sqrt (by positivity)]
        push_cast; ring

/-- The value of a residual energy: `(Σ_{i ∈ s} x_{i+1}²)^{1/2}`. -/
theorem energy_eval (s : List (Fin m)) (x : Fin (m + 1) → ℝ) :
    (Expr.energy s).eval x = Real.sqrt (s.map fun i => x i.succ ^ 2).sum := by
  unfold Expr.energy
  induction s with
  | nil => simp [Expr.hypList, Expr.eval]
  | cons a t ih =>
    cases t with
    | nil => simp [Expr.hypList, Expr.eval, Real.sqrt_sq_eq_abs]
    | cons b t' =>
      simp only [List.map_cons, Expr.hypList] at ih ⊢
      simp only [Expr.eval, ih, List.sum_cons, sq_abs]
      have h0 : 0 ≤ x b.succ ^ 2 + (List.map (fun i => x i.succ ^ 2) t').sum := by
        apply add_nonneg (sq_nonneg _)
        apply List.sum_nonneg; intro y hy
        simp only [List.mem_map] at hy; obtain ⟨i, -, rfl⟩ := hy; exact sq_nonneg _
      rw [Real.sq_sqrt h0]

/-- `energy s` uses only nonnegative scalings. -/
theorem energy_WF (s : List (Fin m)) : (Expr.energy s).WF := by
  unfold Expr.energy
  induction s with
  | nil => simp [Expr.hypList, Expr.WF]
  | cons a t ih =>
    cases t with
    | nil => simp [Expr.hypList, Expr.WF]
    | cons b t' =>
      simp only [List.map_cons, Expr.hypList] at ih ⊢
      exact ⟨trivial, ih⟩

/-- **Circuit soundness** (proof of `thm:online-majorant`, last three sentences): with the
auxiliary coordinate set to one, `F² ≤ (p₀+p₁)p₀ + Σ_i a_i x_i²` with nonnegative `a_i` summing to
`(p₀+p₁)p₁`; the `a_i` depend on `F` only. -/
theorem majorant_sound (e : Expr m) (h : e.WF) :
    0 ≤ Pair.intercept e.pair ∧
      ∃ a : Fin m → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, a i = Pair.trace e.pair ∧
        ∀ y : Fin m → ℝ, e.eval (Fin.cons 1 y) ^ 2 ≤ Pair.intercept e.pair + ∑ i, a i * y i ^ 2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := pair_spec e h
  have hw := weight_nonneg e h
  refine ⟨?_, fun i => e.quad i.succ, fun i => quad_nonneg e h _, ?_, ?_⟩
  · unfold Pair.intercept; rw [← h3]; exact mul_nonneg hw h4
  · unfold Pair.trace; rw [← h3, ← h2]; rfl
  · intro y
    have := eval_sq_le e h (Fin.cons 1 y)
    rw [Fin.sum_univ_succ] at this
    simp only [Fin.cons_zero, Fin.cons_succ, one_pow, mul_one] at this
    unfold Pair.intercept
    rw [← h3, ← h1]
    exact this

/-- Use with a majorized quantity: any `0 ≤ v ≤ F(x)` obeys the same quadratic bound. -/
theorem majorant_of_le (e : Expr m) (h : e.WF) :
    ∃ a : Fin m → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, a i = Pair.trace e.pair ∧
      ∀ (y : Fin m → ℝ) (v : ℝ), 0 ≤ v → v ≤ e.eval (Fin.cons 1 y) →
        v ^ 2 ≤ Pair.intercept e.pair + ∑ i, a i * y i ^ 2 := by
  obtain ⟨-, a, ha, hs, hb⟩ := majorant_sound e h
  refine ⟨a, ha, hs, fun y v hv hle => ?_⟩
  exact le_trans (pow_le_pow_left₀ hv hle 2) (hb y)

end FalconQ64.Math.ErrorCircuit
