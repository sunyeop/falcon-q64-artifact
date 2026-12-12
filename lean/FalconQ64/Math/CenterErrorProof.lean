/-
The proof of `Math.CenterError.center_error_circuit`
(the main obligation of Theorem `thm:online-majorant`, `center_error.tex`).

Paper: `center_error.tex` §"Ideal and fixed-point centers for the same history" (the
displacement identity `c^fx − c⁰ = eK + r(I+K)`), §"Errors in the stored multipliers and the
traversal"; `online.tex` (`sec:online`): eq. `eq:on-circuit`, eq. `eq:on-top`, eq. `eq:on-rec`,
§`sec:quadratic-proof`.

Route (as the paper, with the r₊r₋ factor of `Cert.Online.total`):
1. Minkowski on the three center sequences `c^fx, c̃, c⁰` (normalized by the stored standard deviations σ̃):
   `√W ≤ ‖c^fx − c̃‖ + ‖c̃ − c⁰‖`, and `‖c̃ − c⁰‖ ≤ √M ‖z − c̃‖ ≤ √M (E_all + ‖c^fx − c̃‖)`
   (`stored_ideal_close`), hence `√W ≤ √M E_all + (1+√M) ρ`, `ρ = ‖c^fx − c̃‖` (`disp_split`).
   `stored_ideal_close` (center_error.tex displacement identity `c̃ − c⁰ = (z − c̃)K`, without
   matrices): the input `−F_v` puts every exact center on the history (`negF_run`), so for each
   polynomial `c̃ − c⁰` at a common input is a difference of center shifts and
   `stored_shift_close` gives `κ ‖z − c̃‖` (`κ = kInner`, one tree, `J_inner/4`); the root
   coupling `(M̃ − M)R` is bounded through `ideal_energy` by `√(J_root/2)` times the ideal
   right distance (`quad_root_le`); then `‖D‖ ≤ √(2κ² + β'²) ‖y‖` (`alg_combine`) and the standard-deviation
   conversions `r₋ r₊` (`sigma_conv`); `r₋ r₊ √(2κ² + β'²) ≤ √M` (`perturb_numeric`).
2. `ρ² = ρ_R² + ρ_L²` (right polynomial visits first, then left; `rho_split`).
3. `ρ_R`: `subtree_bounds` from the zero input. `ρ_L ≤ ρ_L' + ‖c̃_L(fixed-point input) −
   c̃_L(stored input)‖` (`left_triangle`); the first term is `subtree_bounds` at the fixed-point
   left input, bounded by `top_left_input` (`T_L`, eq. `eq:on-top`); the second is split at
   `storedRoot(R̃) + M_ℓ(R^fx − R̃)` (`centerDiff_triangle`): `stored_gain` on
   `[fxRootMul − storedRoot](R^fx) + (M̃ − M)(R^fx − R̃)` (≤ `2u` by `fxRootMul_error`,
   `d₀ 𝓥_R` by `storedRoot_sub_le`) and `left_gain_idealRoot` (`χ₂ 𝓥_R`); total
   `2u g_n + (χ₂ + d₀ g_n) 𝓥_R`.
4. The expressions of `subtree_bounds`/`top_left_input` are padded to exactly the certified pairs
   (`pad`), embedded into the `2n` coordinates (`emap`, `shiftC`, `coords_right/left`), and
   combined in the order of `Cert.Online.total`, so the pair of the final expression equals the
   certified pair (`circuit_main`, `hpair`).

Uses: `subtree_bounds`, `top_left_input`,
`fxRootMul_error`, `certParams_valid` (`Math/WalkError.lean`); `stored_shift_close`,
`ideal_energy`, `stored_gain`, `storedRoot_sub_le`, `left_gain_idealRoot`,
`certParams_gainParams` (`Math/StoredTreeGain.lean`). No `sorry` in this file.
-/
import FalconQ64.Math.WalkError
import FalconQ64.Math.StoredTreeGain

namespace FalconQ64.Math.CenterErrorProof

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.Storage FalconQ64.Spec.ErrorCircuit
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Math.WalkError

/-! ### 1. Expressions: embedding and padding -/

/-- Coordinate map `0 ↦ 0`, `i ↦ i + off`. -/
def shiftC {m M : ℕ} (off : ℕ) (h : m + off ≤ M) (i : Fin (m + 1)) : Fin (M + 1) :=
  if i.val = 0 then 0 else ⟨i.val + off, by have := i.isLt; omega⟩

/-- Relabel the coordinates of an expression. -/
def emap {m M : ℕ} (φ : Fin (m + 1) → Fin (M + 1)) : Expr m → Expr M
  | .coord i => .coord (φ i)
  | .scale c e => .scale c (emap φ e)
  | .add e f => .add (emap φ e) (emap φ f)
  | .hyp e f => .hyp (emap φ e) (emap φ f)

theorem emap_eval {m M : ℕ} (φ : Fin (m + 1) → Fin (M + 1)) (e : Expr m) (x : Fin (M + 1) → ℝ) :
    (emap φ e).eval x = e.eval (fun i => x (φ i)) := by
  induction e with
  | coord i => rfl
  | scale c e ih => simp only [emap, Expr.eval, ih]
  | add e f ihe ihf => simp only [emap, Expr.eval, ihe, ihf]
  | hyp e f ihe ihf => simp only [emap, Expr.eval, ihe, ihf]

theorem emap_WF {m M : ℕ} (φ : Fin (m + 1) → Fin (M + 1)) (e : Expr m) (h : e.WF) :
    (emap φ e).WF := by
  induction e with
  | coord i => trivial
  | scale c e ih => exact ⟨h.1, ih h.2⟩
  | add e f ihe ihf => exact ⟨ihe h.1, ihf h.2⟩
  | hyp e f ihe ihf => exact ⟨ihe h.1, ihf h.2⟩

theorem emap_pair {m M : ℕ} (φ : Fin (m + 1) → Fin (M + 1)) (h0 : φ 0 = 0)
    (h1 : ∀ i, i ≠ 0 → φ i ≠ 0) (e : Expr m) : (emap φ e).pair = e.pair := by
  induction e with
  | coord i =>
    simp only [emap, Expr.pair]
    by_cases hi : i = 0
    · subst hi; simp [h0]
    · simp [hi, h1 i hi]
  | scale c e ih => simp only [emap, Expr.pair, ih]
  | add e f ihe ihf => simp only [emap, Expr.pair, ihe, ihf]
  | hyp e f ihe ihf => simp only [emap, Expr.pair, ihe, ihf]

theorem shiftC_zero {m M : ℕ} (off : ℕ) (h : m + off ≤ M) : shiftC off h 0 = 0 := by
  simp [shiftC]

theorem shiftC_ne {m M : ℕ} (off : ℕ) (h : m + off ≤ M) (i : Fin (m + 1)) (hi : i ≠ 0) :
    shiftC off h i ≠ 0 := by
  have hv : i.val ≠ 0 := fun e => hi (Fin.ext e)
  simp only [shiftC, hv, ↓reduceIte]
  intro e
  have := congrArg Fin.val e
  simp at this
  omega

theorem emap_shift_pair {m M : ℕ} (off : ℕ) (h : m + off ≤ M) (e : Expr m) :
    (emap (shiftC off h) e).pair = e.pair :=
  emap_pair _ (shiftC_zero off h) (shiftC_ne off h) e

/-- Pad an expression to the pair `p` (adds `(p₀ − e₀) x₀` and `(p₁ − e₁) |x_j|`). -/
noncomputable def pad {m : ℕ} (j : Fin (m + 1)) (e : Expr m) (p : Pair) : Expr m :=
  .add (.add e (.scale (p.1 - e.pair.1) (.coord 0))) (.scale (p.2 - e.pair.2) (.coord j))

theorem pad_pair {m : ℕ} (j : Fin (m + 1)) (hj : j ≠ 0) (e : Expr m) (p : Pair) :
    (pad j e p).pair = p := by
  simp only [pad, Expr.pair, hj, ↓reduceIte, Pair.add, Pair.scale, Pair.absolute]
  ext <;> simp

theorem pad_WF {m : ℕ} (j : Fin (m + 1)) (e : Expr m) (p : Pair) (h : e.WF)
    (h1 : e.pair.1 ≤ p.1) (h2 : e.pair.2 ≤ p.2) : (pad j e p).WF :=
  ⟨⟨h, sub_nonneg.2 h1, trivial⟩, sub_nonneg.2 h2, trivial⟩

theorem pad_eval_ge {m : ℕ} (j : Fin (m + 1)) (e : Expr m) (p : Pair)
    (h1 : e.pair.1 ≤ p.1) (h2 : e.pair.2 ≤ p.2) (x : Fin (m + 1) → ℝ) :
    e.eval x ≤ (pad j e p).eval x := by
  simp only [pad, Expr.eval]
  have a1 : 0 ≤ (p.1 - e.pair.1) * |x 0| := mul_nonneg (sub_nonneg.2 h1) (abs_nonneg _)
  have a2 : 0 ≤ (p.2 - e.pair.2) * |x j| := mul_nonneg (sub_nonneg.2 h2) (abs_nonneg _)
  linarith

/-! ### 2. Sums, lists and Minkowski -/

theorem sum_zip_map {α β : Type} (Fn : α × β → ℝ) (dα : α) (dβ : β) (l1 : List α) :
    ∀ (l2 : List β) (m : ℕ), l1.length = m → l2.length = m →
      ((l1.zip l2).map Fn).sum = ∑ j ∈ Finset.range m, Fn (l1.getD j dα, l2.getD j dβ) := by
  induction l1 with
  | nil =>
    intro l2 m h1 h2
    subst h1
    simp
  | cons a l1 ih =>
    intro l2 m h1 h2
    cases l2 with
    | nil => simp at h1 h2; omega
    | cons b l2 =>
      simp only [List.length_cons] at h1 h2
      subst h1
      rw [List.zip_cons_cons, List.map_cons, List.sum_cons, Finset.sum_range_succ',
        ih l2 l1.length rfl (by omega)]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      ring

/-- Minkowski for the weighted norm `√(Σ u_i²/s_i²)`. -/
theorem mink_div (N : ℕ) (s u v : ℕ → ℝ) :
    Real.sqrt (∑ i ∈ Finset.range N, (u i + v i) ^ 2 / s i ^ 2) ≤
      Real.sqrt (∑ i ∈ Finset.range N, u i ^ 2 / s i ^ 2) +
        Real.sqrt (∑ i ∈ Finset.range N, v i ^ 2 / s i ^ 2) := by
  have e : ∀ w : ℕ → ℝ, ∑ i ∈ Finset.range N, w i ^ 2 / s i ^ 2 =
      ∑ i ∈ Finset.range N, w i ^ 2 * (1 / s i ^ 2) := by
    intro w; apply Finset.sum_congr rfl; intro i _; ring
  rw [e, e u, e v]
  exact Math.Sensitivity.mink _ _ _ _ (fun i _ => by positivity)

/-- Step 1 of the route: `√W ≤ k E_all + (1+k) ρ` from `‖c̃ − c⁰‖ ≤ k ‖z − c̃‖`. -/
theorem disp_split (N : ℕ) (a b c z s : ℕ → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hA : Real.sqrt (∑ i ∈ Finset.range N, (b i - c i) ^ 2 / s i ^ 2) ≤
      k * Real.sqrt (∑ i ∈ Finset.range N, (z i - b i) ^ 2 / s i ^ 2)) :
    Real.sqrt (∑ i ∈ Finset.range N, (a i - c i) ^ 2 / s i ^ 2) ≤
      k * Real.sqrt (∑ i ∈ Finset.range N, (z i - a i) ^ 2 / s i ^ 2) +
        (1 + k) * Real.sqrt (∑ i ∈ Finset.range N, (a i - b i) ^ 2 / s i ^ 2) := by
  have h1 := mink_div N s (fun i => a i - b i) (fun i => b i - c i)
  have h2 := mink_div N s (fun i => z i - a i) (fun i => a i - b i)
  simp only [sub_add_sub_cancel] at h1 h2
  nlinarith

/-! ### 3. Structure of the walk -/

theorem walk_centers_getD {α : Type} (w : WalkOut α) (n : ℕ) (hR : w.right.visits.length = n)
    (hL : w.left.visits.length = n) (d : α) (i : ℕ) (hi : i < 2 * n) :
    (w.centers n).getD i d =
      if i < n then (w.right.visits.getD i ⟨0, 0, d⟩).center
      else (w.left.visits.getD (i - n) ⟨0, 0, d⟩).center := by
  unfold WalkOut.centers WalkOut.visits
  rw [List.getD_eq_getElem _ _ (by simp [hR, hL]; omega), List.getElem_map]
  split_ifs with h
  · rw [List.getElem_append_left (by simpa [hR] using h), List.getElem_map,
      List.getD_eq_getElem _ _ (by omega)]
  · rw [List.getElem_append_right (by simp [hR]; omega)]
    simp only [List.length_map, hR]
    rw [List.getD_eq_getElem _ _ (by omega)]

/-- Slot of visit `j` of a whole polynomial subtree. -/
theorem walkTree_slot {α : Type} (A : Arith α) (n K : ℕ) (tree : Bool) (res : ℕ → ℤ)
    (z : History) (t : WalkPoly α) (dv : Visit α) (j : ℕ) (hj : j < 2 ^ (K + 1)) :
    ((walkTree A n tree res z K 0 0 t).visits.getD j dv).slot =
      (if tree then n / 2 + (2 ^ K - 1 - j / 2) else 2 ^ K - 1 - j / 2) := by
  have := (Math.Walk.walkTree_visit_coord A n tree res z K 0 0 t dv j hj).2
  simpa using this

section WalkFacts

variable {α : Type} (A : Arith α) {n K : ℕ} (hm : 2 ^ (K + 1) = n) (tg : Target) (z : History)
include hm

theorem walk_right_eq : (walk A n tg z).right = walkTree A n true tg.a1 z K 0 0 (fun _ => A.zero) := by
  have hL : leafLevel n = K := (Math.Walk.mw_leafLevel K n hm.symm).1
  simp only [walk, hL]

theorem walk_left_eq : (walk A n tg z).left =
    walkTree A n false tg.a0 (fun s => z (n + s)) K 0 0 (walk A n tg z).leftIn := by
  have hL : leafLevel n = K := (Math.Walk.mw_leafLevel K n hm.symm).1
  simp only [walk, hL]

theorem walk_right_len : (walk A n tg z).right.visits.length = n := by
  rw [walk_right_eq A hm, Math.Walk.walkTree_len, hm]

theorem walk_left_len : (walk A n tg z).left.visits.length = n := by
  rw [walk_left_eq A hm, Math.Walk.walkTree_len, hm]

theorem walk_right_slot (d : Visit α) (j : ℕ) (hj : j < n) :
    ((walk A n tg z).right.visits.getD j d).slot = stepSlot n j := by
  have hN : n / 2 = 2 ^ K := (Math.Walk.mw_leafLevel K n hm.symm).2
  rw [walk_right_eq A hm, walkTree_slot _ _ _ _ _ _ _ _ _ (by omega)]
  simp only [if_true, stepSlot, stepPos, hj, ite_true, hN]

theorem walk_left_slot (d : Visit α) (j : ℕ) (hj : j < n) :
    ((walk A n tg z).left.visits.getD j d).slot = stepSlot n (n + j) := by
  have hN : n / 2 = 2 ^ K := (Math.Walk.mw_leafLevel K n hm.symm).2
  rw [walk_left_eq A hm, walkTree_slot _ _ _ _ _ _ _ _ _ (by omega)]
  have : ¬ (n + j < n) := by omega
  simp only [Bool.false_eq_true, if_false, stepSlot, stepPos, this, ite_false, hN]
  congr 2; omega

end WalkFacts

/-- Fixed-point centers in traversal order, right polynomial. -/
theorem cFx_right {S : Walk.Tables} {t : ExpandedKey} {n K : ℕ} (htn : t.n = n)
    (hm : 2 ^ (K + 1) = n) (tg : Target) (z : History) (j : ℕ) (hj : j < n) :
    (Walk.cFx S t tg z).getD j 0 = ((walk (fxArith S t) n tg z).right.visits.getD j ⟨0, 0, 0⟩).center := by
  unfold Walk.cFx
  rw [htn, walk_centers_getD _ n (walk_right_len _ hm tg z) (walk_left_len _ hm tg z) 0 j (by omega),
    if_pos hj]

theorem cFx_left {S : Walk.Tables} {t : ExpandedKey} {n K : ℕ} (htn : t.n = n)
    (hm : 2 ^ (K + 1) = n) (tg : Target) (z : History) (j : ℕ) (hj : j < n) :
    (Walk.cFx S t tg z).getD (n + j) 0 =
      ((walk (fxArith S t) n tg z).left.visits.getD j ⟨0, 0, 0⟩).center := by
  unfold Walk.cFx
  rw [htn, walk_centers_getD _ n (walk_right_len _ hm tg z) (walk_left_len _ hm tg z) 0 (n + j)
    (by omega), if_neg (by omega), Nat.add_sub_cancel_left]

theorem cStored_right {S : Walk.Tables} {t : ExpandedKey} {n K : ℕ} (htn : t.n = n)
    (hm : 2 ^ (K + 1) = n) (tg : Target) (z : History) (j : ℕ) (hj : j < n) :
    (Walk.cStored S t tg z).getD j 0 =
      ((walk (storedArith S t) n tg z).right.visits.getD j ⟨0, 0, 0⟩).center := by
  unfold Walk.cStored
  rw [htn, walk_centers_getD _ n (walk_right_len _ hm tg z) (walk_left_len _ hm tg z) 0 j (by omega),
    if_pos hj]

theorem cStored_left {S : Walk.Tables} {t : ExpandedKey} {n K : ℕ} (htn : t.n = n)
    (hm : 2 ^ (K + 1) = n) (tg : Target) (z : History) (j : ℕ) (hj : j < n) :
    (Walk.cStored S t tg z).getD (n + j) 0 =
      ((walk (storedArith S t) n tg z).left.visits.getD j ⟨0, 0, 0⟩).center := by
  unfold Walk.cStored
  rw [htn, walk_centers_getD _ n (walk_right_len _ hm tg z) (walk_left_len _ hm tg z) 0 (n + j)
    (by omega), if_neg (by omega), Nat.add_sub_cancel_left]

/-! ### 4. Coordinates of the subtrees inside the `2n` coordinates -/

theorem subResid_right {S : Walk.Tables} {t : ExpandedKey} {n K : ℕ} (htn : t.n = n)
    (hm : 2 ^ (K + 1) = n) (tg : Target) (z : History) (j : ℕ) (hj : j < n) :
    subResid t n true z (walk (fxArith S t) n tg z).right j = Walk.stdResidual S t tg z j := by
  have hN : n / 2 = 2 ^ K := (Math.Walk.mw_leafLevel K n hm.symm).2
  have hslot := walk_right_slot (fxArith S t) hm tg z ⟨0, 0, 0⟩ j hj
  have hsl : stepSlot n j = n / 2 + (n / 2 - 1 - j / 2) := by
    simp only [stepSlot, stepPos, hj, ite_true]
  unfold subResid Walk.stdResidual Walk.storedSigma
  dsimp only
  rw [hslot, ← cFx_right htn hm tg z j hj, htn, hsl, if_pos rfl]
  have h2 : 2 * (n / 2 - 1 - (n / 2 + (n / 2 - 1 - j / 2) - n / 2)) + j % 2 = j := by omega
  rw [h2]

theorem subResid_left {S : Walk.Tables} {t : ExpandedKey} {n K : ℕ} (htn : t.n = n)
    (hm : 2 ^ (K + 1) = n) (tg : Target) (z : History) (j : ℕ) (hj : j < n) :
    subResid t n false (fun s => z (n + s)) (walk (fxArith S t) n tg z).left j =
      Walk.stdResidual S t tg z (n + j) := by
  have hN : n / 2 = 2 ^ K := (Math.Walk.mw_leafLevel K n hm.symm).2
  have hslot := walk_left_slot (fxArith S t) hm tg z ⟨0, 0, 0⟩ j hj
  have hsl : stepSlot n (n + j) = n / 2 - 1 - j / 2 := by
    have : ¬ (n + j < n) := by omega
    simp only [stepSlot, stepPos, this, ite_false]
    congr 2; omega
  unfold subResid Walk.stdResidual Walk.storedSigma
  dsimp only
  rw [hslot, ← cFx_left htn hm tg z j hj, htn, hsl]
  simp only [Bool.false_eq_true, if_false, ite_false]
  have h2 : 2 * (n / 2 - 1 - (n / 2 - 1 - j / 2)) + j % 2 = j := by omega
  rw [h2]

/-- The global coordinates `x₀ = 1`, `x_{i+1} = stdResidual i`. -/
noncomputable def gcoords (S : Walk.Tables) (t : ExpandedKey) (n : ℕ) (tg : Target) (z : History) :
    Fin (2 * n + 1) → ℝ :=
  Fin.cons 1 (fun i : Fin (2 * n) => Walk.stdResidual S t tg z i)

theorem coords_right {S : Walk.Tables} {t : ExpandedKey} {n K : ℕ} (htn : t.n = n)
    (hm : 2 ^ (K + 1) = n) (tg : Target) (z : History) (m : ℕ) (hmn : m ≤ n) (h : m + 0 ≤ 2 * n) :
    subCoords t n true z (walk (fxArith S t) n tg z).right m =
      fun j => gcoords S t n tg z (shiftC 0 h j) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [subCoords, gcoords, shiftC_zero]
  · have e : shiftC 0 h j.succ = (⟨j.val, by omega⟩ : Fin (2 * n)).succ := by
      ext; simp [shiftC]
    rw [e]
    simp only [subCoords, gcoords, Fin.cons_succ]
    exact subResid_right htn hm tg z j (by omega)

theorem coords_left {S : Walk.Tables} {t : ExpandedKey} {n K : ℕ} (htn : t.n = n)
    (hm : 2 ^ (K + 1) = n) (tg : Target) (z : History) (m : ℕ) (hmn : m ≤ n) (h : m + n ≤ 2 * n) :
    subCoords t n false (fun s => z (n + s)) (walk (fxArith S t) n tg z).left m =
      fun j => gcoords S t n tg z (shiftC n h j) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [subCoords, gcoords, shiftC_zero]
  · have e : shiftC n h j.succ = (⟨n + j.val, by omega⟩ : Fin (2 * n)).succ := by
      ext; simp [shiftC]; omega
    rw [e]
    simp only [subCoords, gcoords, Fin.cons_succ]
    exact subResid_left htn hm tg z j (by omega)

/-! ### 5. The normalized center errors of the walk -/

theorem list_sq_sum_nonneg {β : Type} (l : List β) (F : β → ℝ) : 0 ≤ (l.map fun v => F v ^ 2).sum := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  positivity

theorem subCenterErr_sq (t : ExpandedKey) (A : SubOut ℤ) (B : SubOut ℝ) (m : ℕ)
    (hA : A.visits.length = m) (hB : B.visits.length = m) :
    subCenterErr t A B ^ 2 = ∑ j ∈ Finset.range m,
      (((A.visits.getD j ⟨0, 0, 0⟩).center : ℝ) / 2 ^ 64 - (B.visits.getD j ⟨0, 0, 0⟩).center) ^ 2 /
        ((2 : ℝ) ^ 64 / (t.leaves.getD (A.visits.getD j ⟨0, 0, 0⟩).slot 0 : ℝ)) ^ 2 := by
  unfold subCenterErr
  rw [Real.sq_sqrt (list_sq_sum_nonneg _ _), sum_zip_map _ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ _ _ m hA hB]
  apply Finset.sum_congr rfl
  intro j _
  rw [div_pow]

/-- Step 2 of the route: `ρ² = ρ_R² + ρ_L²`. -/
theorem rho_split {S : Walk.Tables} {t : ExpandedKey} {n K : ℕ} (htn : t.n = n)
    (hm : 2 ^ (K + 1) = n) (tg : Target) (z : History) :
    ∑ i ∈ Finset.range (2 * n),
      (((Walk.cFx S t tg z).getD i 0 : ℝ) / 2 ^ 64 - (Walk.cStored S t tg z).getD i 0) ^ 2 /
        Walk.storedSigma t i ^ 2 =
      subCenterErr t (walk (fxArith S t) n tg z).right (walk (storedArith S t) n tg z).right ^ 2 +
      subCenterErr t (walk (fxArith S t) n tg z).left (walk (storedArith S t) n tg z).left ^ 2 := by
  rw [two_mul, Finset.sum_range_add,
    subCenterErr_sq _ _ _ n (walk_right_len _ hm tg z) (walk_right_len _ hm tg z),
    subCenterErr_sq _ _ _ n (walk_left_len _ hm tg z) (walk_left_len _ hm tg z)]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.1 hj
    rw [cFx_right htn hm tg z j hj', cStored_right htn hm tg z j hj',
      walk_right_slot _ hm tg z _ j hj', Walk.storedSigma, htn]
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.1 hj
    rw [cFx_left htn hm tg z j hj', cStored_left htn hm tg z j hj',
      walk_left_slot _ hm tg z _ j hj', Walk.storedSigma, htn]

/-- Step 3 (left): triangle through the stored left run from the fixed-point input. -/
theorem left_triangle (t : ExpandedKey) (A : SubOut ℤ) (B B' : SubOut ℝ) (m : ℕ)
    (hA : A.visits.length = m) (hB : B.visits.length = m) (hB' : B'.visits.length = m)
    (hsl : ∀ j < m, (B'.visits.getD j ⟨0, 0, 0⟩).slot = (A.visits.getD j ⟨0, 0, 0⟩).slot) :
    subCenterErr t A B ≤ subCenterErr t A B' + Math.StoredTreeGain.centerDiff t B' B := by
  unfold subCenterErr Math.StoredTreeGain.centerDiff Math.StoredTreeGain.centerDiffBy
    Math.StoredTreeGain.leafSigma
  rw [sum_zip_map _ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ _ _ m hA hB, sum_zip_map _ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ _ _ m hA hB',
    sum_zip_map _ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ _ _ m hB' hB]
  set s : ℕ → ℝ := fun j => (2 : ℝ) ^ 64 / (t.leaves.getD (A.visits.getD j ⟨0, 0, 0⟩).slot 0 : ℝ)
  have e3 : ∀ j ∈ Finset.range m,
      (((B'.visits.getD j ⟨0, 0, 0⟩).center - (B.visits.getD j ⟨0, 0, 0⟩).center) /
        ((2 : ℝ) ^ 64 / (t.leaves.getD (B'.visits.getD j ⟨0, 0, 0⟩).slot 0 : ℝ))) ^ 2 =
      ((B'.visits.getD j ⟨0, 0, 0⟩).center - (B.visits.getD j ⟨0, 0, 0⟩).center) ^ 2 / s j ^ 2 := by
    intro j hj
    rw [hsl j (Finset.mem_range.1 hj), div_pow]
  rw [Finset.sum_congr rfl e3]
  have e1 : ∀ (C : SubOut ℝ), ∀ j ∈ Finset.range m,
      ((((A.visits.getD j ⟨0, 0, 0⟩).center : ℝ) / 2 ^ 64 - (C.visits.getD j ⟨0, 0, 0⟩).center) /
        ((2 : ℝ) ^ 64 / (t.leaves.getD (A.visits.getD j ⟨0, 0, 0⟩).slot 0 : ℝ))) ^ 2 =
      (((A.visits.getD j ⟨0, 0, 0⟩).center : ℝ) / 2 ^ 64 - (C.visits.getD j ⟨0, 0, 0⟩).center) ^ 2 /
        s j ^ 2 := by
    intro C j _; rw [div_pow]
  rw [Finset.sum_congr rfl (e1 B), Finset.sum_congr rfl (e1 B')]
  have := mink_div m s
    (fun j => ((A.visits.getD j ⟨0, 0, 0⟩).center : ℝ) / 2 ^ 64 - (B'.visits.getD j ⟨0, 0, 0⟩).center)
    (fun j => (B'.visits.getD j ⟨0, 0, 0⟩).center - (B.visits.getD j ⟨0, 0, 0⟩).center)
  simp only [sub_add_sub_cancel] at this
  exact this

/-- Triangle inequality for the center distance of three exact runs of the same shape. -/
theorem centerDiff_triangle (t : ExpandedKey) (A B C : SubOut ℝ) (m : ℕ)
    (hA : A.visits.length = m) (hB : B.visits.length = m) (hC : C.visits.length = m)
    (hsl : ∀ j < m, (B.visits.getD j ⟨0, 0, 0⟩).slot = (A.visits.getD j ⟨0, 0, 0⟩).slot) :
    Math.StoredTreeGain.centerDiff t A C ≤
      Math.StoredTreeGain.centerDiff t A B + Math.StoredTreeGain.centerDiff t B C := by
  unfold Math.StoredTreeGain.centerDiff Math.StoredTreeGain.centerDiffBy
    Math.StoredTreeGain.leafSigma
  rw [sum_zip_map _ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ _ _ m hA hC, sum_zip_map _ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ _ _ m hA hB,
    sum_zip_map _ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ _ _ m hB hC]
  set s : ℕ → ℝ := fun j => (2 : ℝ) ^ 64 / (t.leaves.getD (A.visits.getD j ⟨0, 0, 0⟩).slot 0 : ℝ)
  have e3 : ∀ j ∈ Finset.range m,
      (((B.visits.getD j ⟨0, 0, 0⟩).center - (C.visits.getD j ⟨0, 0, 0⟩).center) /
        ((2 : ℝ) ^ 64 / (t.leaves.getD (B.visits.getD j ⟨0, 0, 0⟩).slot 0 : ℝ))) ^ 2 =
      ((B.visits.getD j ⟨0, 0, 0⟩).center - (C.visits.getD j ⟨0, 0, 0⟩).center) ^ 2 / s j ^ 2 := by
    intro j hj
    rw [hsl j (Finset.mem_range.1 hj), div_pow]
  rw [Finset.sum_congr rfl e3]
  have e1 : ∀ (D : SubOut ℝ), ∀ j ∈ Finset.range m,
      (((A.visits.getD j ⟨0, 0, 0⟩).center - (D.visits.getD j ⟨0, 0, 0⟩).center) /
        ((2 : ℝ) ^ 64 / (t.leaves.getD (A.visits.getD j ⟨0, 0, 0⟩).slot 0 : ℝ))) ^ 2 =
      ((A.visits.getD j ⟨0, 0, 0⟩).center - (D.visits.getD j ⟨0, 0, 0⟩).center) ^ 2 / s j ^ 2 := by
    intro D j _; rw [div_pow]
  rw [Finset.sum_congr rfl (e1 C), Finset.sum_congr rfl (e1 B)]
  have := mink_div m s
    (fun j => (A.visits.getD j ⟨0, 0, 0⟩).center - (B.visits.getD j ⟨0, 0, 0⟩).center)
    (fun j => (B.visits.getD j ⟨0, 0, 0⟩).center - (C.visits.getD j ⟨0, 0, 0⟩).center)
  simp only [sub_add_sub_cancel] at this
  exact this

/-- Minkowski for the normalized norm (`wnormR`). -/
theorem wnormR_add (m : ℕ) (a b : WalkPoly ℝ) :
    Math.StoredTreeGain.wnormR m (fun i => a i + b i) ≤
      Math.StoredTreeGain.wnormR m a + Math.StoredTreeGain.wnormR m b := by
  unfold Math.StoredTreeGain.wnormR
  have e : ∀ w : WalkPoly ℝ, 2 / (m : ℝ) * ∑ i ∈ Finset.range m, w i ^ 2 =
      ∑ i ∈ Finset.range m, w i ^ 2 * (2 / m) := by
    intro w; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  rw [e, e a, e b]
  exact Math.Sensitivity.mink _ _ _ _ (fun i _ => by positivity)

/-- `E_all` as the energy expression of all `2n` coordinates. -/
theorem energy_eq (S : Walk.Tables) (t : ExpandedKey) (n : ℕ) (tg : Target) (z : History) :
    (Expr.energy (List.finRange (2 * n))).eval (gcoords S t n tg z) =
      Real.sqrt (∑ i ∈ Finset.range (2 * n),
        ((z i : ℝ) - ((Walk.cFx S t tg z).getD i 0 : ℝ) / 2 ^ 64) ^ 2 / Walk.storedSigma t i ^ 2) := by
  rw [Math.ErrorCircuit.energy_eval, ← List.ofFn_eq_map, List.sum_ofFn, Finset.sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [gcoords, Fin.cons_succ, Walk.stdResidual, div_pow]

/-! ### 7. Nonnegative slopes of the certified affine bounds -/

theorem subtree_slopes_nonneg (P : Cert.Online.Params) (hom : ∀ lm, 0 ≤ P.omega lm)
    (hell : ∀ m, 0 ≤ P.ell m) (hg : ∀ m, 0 ≤ P.gain m) (hr : ∀ m, 0 ≤ P.retGain m) :
    ∀ lm, 0 ≤ (Cert.Online.subtree P lm).ret.slope ∧ 0 ≤ (Cert.Online.subtree P lm).err.slope ∧
      0 ≤ (Cert.Online.subtree P lm).center.slope := by
  intro lm
  induction lm with
  | zero =>
    simp [Cert.Online.subtree, Cert.Online.leafState, Cert.Online.Aff.fixed, Cert.Online.Aff.scale]
  | succ l ih =>
    cases l with
    | zero =>
      simp [Cert.Online.subtree, Cert.Online.leafState, Cert.Online.Aff.fixed, Cert.Online.Aff.scale]
    | succ l =>
      obtain ⟨h1, h2, h3⟩ := ih
      have a1 := hom (l + 2)
      have a2 := hell (2 ^ (l + 2))
      have a3 := hg (2 ^ (l + 2) / 2)
      have a4 := hr (2 ^ (l + 2))
      show 0 ≤ (Cert.Online.levelStep P (l + 2) (Cert.Online.subtree P (l + 1))).ret.slope ∧
        0 ≤ (Cert.Online.levelStep P (l + 2) (Cert.Online.subtree P (l + 1))).err.slope ∧
        0 ≤ (Cert.Online.levelStep P (l + 2) (Cert.Online.subtree P (l + 1))).center.slope
      simp only [Cert.Online.levelStep, Cert.Online.Aff.add, Cert.Online.Aff.scale,
        Cert.Online.Aff.compose, Cert.Online.Aff.bracket, Cert.Online.Aff.fixed]
      refine ⟨by positivity, by positivity, by positivity⟩

/-! ### 7b. The stored tree against the ideal tree on a common history

center_error.tex displacement identity `c̃ − c⁰ = (z − c̃)K`, in the route of
`Math/StoredTreeGain.lean`: no matrices. For each polynomial the input `−F_v` (minus the Fourier
return) puts every exact center on the history (`negF_run`, any slot multipliers), so the
displacement `c̃ − c⁰` at a common input is a difference of two center shifts and
`stored_shift_close` applies; the root coupling uses `ideal_energy` and `J_root`. -/

theorem getD_zip {α β : Type} (l : List α) (l' : List β) (d : α) (d' : β) (j : ℕ)
    (h1 : j < l.length) (h2 : j < l'.length) :
    (l.zip l').getD j (d, d') = (l.getD j d, l'.getD j d') := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_zip,
    List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]

/-- Center of visit `j` (default visit `⟨0, 0, 0⟩`). -/
noncomputable def cen (A : SubOut ℝ) (j : ℕ) : ℝ := (A.visits.getD j ⟨0, 0, 0⟩).center

/-- Slot of visit `j`. -/
def slt (A : SubOut ℝ) (j : ℕ) : ℕ := (A.visits.getD j ⟨0, 0, 0⟩).slot

theorem centerDiffBy_eq (σ : ℕ → ℝ) (A B : SubOut ℝ) (m : ℕ) (hA : A.visits.length = m)
    (hB : B.visits.length = m) :
    Math.StoredTreeGain.centerDiffBy σ A B =
      Real.sqrt (∑ j ∈ Finset.range m, (cen A j - cen B j) ^ 2 / σ (slt A j) ^ 2) := by
  unfold Math.StoredTreeGain.centerDiffBy
  rw [sum_zip_map _ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ _ _ m hA hB]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [div_pow]; rfl

theorem shiftDist_eq (σ : ℕ → ℝ) (A1 A2 B1 B2 : SubOut ℝ) (m : ℕ) (h1 : A1.visits.length = m)
    (h2 : A2.visits.length = m) (h3 : B1.visits.length = m) (h4 : B2.visits.length = m) :
    Math.StoredTreeGain.shiftDist σ A1 A2 B1 B2 =
      Real.sqrt (∑ j ∈ Finset.range m,
        ((cen A1 j - cen A2 j) - (cen B1 j - cen B2 j)) ^ 2 / σ (slt A1 j) ^ 2) := by
  unfold Math.StoredTreeGain.shiftDist
  rw [sum_zip_map _ (⟨0, 0, 0⟩, ⟨0, 0, 0⟩) (⟨0, 0, 0⟩, ⟨0, 0, 0⟩) _ _ m (by simp [h1, h2])
    (by simp [h3, h4])]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.1 hj
  rw [getD_zip A1.visits A2.visits ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ j (by omega) (by omega),
    getD_zip B1.visits B2.visits ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ j (by omega) (by omega)]
  rw [div_pow]; rfl

theorem exSplit_congr (q : ℕ) (x y : WalkPoly ℝ) (h : ∀ i < 4 * q, x i = y i) (i : ℕ)
    (hi : i < 2 * q) :
    (exSplit (4 * q) x).1 i = (exSplit (4 * q) y).1 i ∧
      (exSplit (4 * q) x).2 i = (exSplit (4 * q) y).2 i := by
  have e : 4 * q / 2 = 2 * q := by omega
  rcases lt_or_ge i q with hiq | hiq
  · obtain ⟨a1, -, a3, -⟩ := exSplit_at q i hiq x
    obtain ⟨b1, -, b3, -⟩ := exSplit_at q i hiq y
    rw [a1, a3, b1, b3]
    simp only [exSplitSlot, e]
    rw [h (2 * i) (by omega), h (2 * i + 1) (by omega), h (2 * q + 2 * i) (by omega),
      h (2 * q + 2 * i + 1) (by omega)]
    exact ⟨rfl, rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, i = q + k := ⟨i - q, by omega⟩
    obtain ⟨-, a2, -, a4⟩ := exSplit_at q k (by omega) x
    obtain ⟨-, b2, -, b4⟩ := exSplit_at q k (by omega) y
    rw [a2, a4, b2, b4]
    simp only [exSplitSlot, e]
    rw [h (2 * k) (by omega), h (2 * k + 1) (by omega), h (2 * q + 2 * k) (by omega),
      h (2 * q + 2 * k + 1) (by omega)]
    exact ⟨rfl, rfl⟩

theorem exSplit_neg_merge (q : ℕ) (f0 f1 : WalkPoly ℝ) (i : ℕ) (hi : i < 2 * q) :
    (exSplit (4 * q) (fun j => -exMerge (4 * q) f0 f1 j)).1 i = -f0 i ∧
      (exSplit (4 * q) (fun j => -exMerge (4 * q) f0 f1 j)).2 i = -f1 i := by
  have e : 4 * q / 2 = 2 * q := by omega
  have e4 : 4 * q / 4 = q := by omega
  rcases lt_or_ge i q with hiq | hiq
  · obtain ⟨a1, -, a3, -⟩ := exSplit_at q i hiq (fun j => -exMerge (4 * q) f0 f1 j)
    obtain ⟨m1, m2, m3, m4⟩ := exMerge_at q i hiq f0 f1
    rw [a1, a3]
    simp only [exSplitSlot, e, e4]
    rw [m1, m2, m3, m4]
    simp only [exMergeSlot, e4]
    have hcs := Real.sin_sq_add_cos_sq (theta (q + i))
    constructor
    · ring
    · linear_combination (-(f1 i)) * hcs
  · obtain ⟨k, rfl⟩ : ∃ k, i = q + k := ⟨i - q, by omega⟩
    obtain ⟨-, a2, -, a4⟩ := exSplit_at q k (by omega) (fun j => -exMerge (4 * q) f0 f1 j)
    obtain ⟨m1, m2, m3, m4⟩ := exMerge_at q k (by omega) f0 f1
    rw [a2, a4]
    simp only [exSplitSlot, e, e4]
    rw [m1, m2, m3, m4]
    simp only [exMergeSlot, e4]
    have hcs := Real.sin_sq_add_cos_sq (theta (q + k))
    constructor
    · ring
    · linear_combination (-(f1 (q + k))) * hcs

theorem slotMul_zero_below (q : ℕ) (W : ℕ → ℝ × ℝ) (r : WalkPoly ℝ)
    (hr : ∀ i < 2 * q, r i = 0) (i : ℕ) (hi : i < 2 * q) : slotMul (4 * q) W r i = 0 := by
  unfold slotMul cmul
  have e : 4 * q / 4 = q := by omega
  simp only [e]
  split_ifs with h
  · rw [hr i hi, hr (q + i) (by omega)]; ring
  · rw [hr (i - q) (by omega), hr i hi]; ring

/-- The input `−F_v` puts every center of an exact subtree on the history (any slot
multipliers): visit `j` has center `z` at its local step. -/
theorem negF_run (W : ℕ → ℕ → ℕ → ℕ → ℝ × ℝ) (rm : WalkPoly ℝ → WalkPoly ℝ) (n : ℕ) (tree : Bool)
    (res : ℕ → ℤ) (zl : History) (k : ℕ) :
    ∀ (d p : ℕ) (t : WalkPoly ℝ), (∀ i < 2 ^ (k + 1), t i = -Math.Walk.fourierReturn n res zl k p i) →
      ∀ j < 2 ^ (k + 1),
        cen (walkTree (exactArith (fun m d p r => slotMul m (W m d p) r) rm) n tree res zl k d p t) j =
          (zl (2 * (n / 2 - 1 - ((p + 1) * 2 ^ k - 1 - j / 2)) + j % 2) : ℝ) := by
  induction k with
  | zero =>
    intro d p t ht j hj
    have h0 := ht 0 (by norm_num)
    have h1 := ht 1 (by norm_num)
    simp only [Math.Walk.fourierReturn, if_pos, one_ne_zero, ↓reduceIte] at h0 h1
    norm_num at hj
    interval_cases j
    · simp only [cen, walkTree, exactArith, List.getD_cons_zero, h0]
      simp
    · simp only [cen, walkTree, exactArith, List.getD_cons_succ, List.getD_cons_zero, h1]
      simp
  | succ k ih =>
    intro d p t ht j hj
    set A := exactArith (fun m d p r => slotMul m (W m d p) r) rm with hA
    have e4 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    have hk2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hk3 : 2 ^ (k + 1 + 1) = 4 * 2 ^ k := by ring
    set F0 := Math.Walk.fourierReturn n res zl k (2 * p)
    set F1 := Math.Walk.fourierReturn n res zl k (2 * p + 1)
    have hsp : ∀ i < 2 ^ (k + 1), (exSplit (2 ^ (k + 2)) t).1 i = -F0 i ∧
        (exSplit (2 ^ (k + 2)) t).2 i = -F1 i := by
      intro i hi
      rw [e4]
      have hc := exSplit_congr (2 ^ k) t (fun j => -exMerge (4 * 2 ^ k) F0 F1 j)
        (fun i' hi' => by
          rw [ht i' (by omega)]
          show -exMerge (2 ^ (k + 2)) F0 F1 i' = _
          rw [e4]) i (by omega)
      have hm := exSplit_neg_merge (2 ^ k) F0 F1 i (by omega)
      exact ⟨hc.1.trans hm.1, hc.2.trans hm.2⟩
    have hRret : ∀ i < 2 ^ (k + 1),
        (walkTree A n tree res zl k (d + 1) (2 * p + 1) (A.split (2 ^ (k + 2)) t).2).ret i = 0 := by
      intro i hi
      rw [Math.Walk.walk_return_cancellation _ _ n tree res zl k (d + 1) (2 * p + 1) _ i hi]
      show (exSplit (2 ^ (k + 2)) t).2 i + F1 i = 0
      rw [(hsp i hi).2]; ring
    have hcorr : ∀ i < 2 ^ (k + 1), A.correct (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p)
        (walkTree A n tree res zl k (d + 1) (2 * p + 1) (A.split (2 ^ (k + 2)) t).2).ret i = 0 := by
      intro i hi
      show slotMul (2 ^ (k + 2)) (W (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p)) _ i = 0
      have := slotMul_zero_below (2 ^ k) (W (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p))
        (walkTree A n tree res zl k (d + 1) (2 * p + 1) (A.split (2 ^ (k + 2)) t).2).ret
        (fun i' hi' => hRret i' (by omega)) i (by omega)
      rwa [← e4] at this
    rw [Math.Walk.walkTree_succ]
    unfold cen
    simp only []
    by_cases hjk : j < 2 ^ (k + 1)
    · rw [List.getD_append _ _ _ _ (by rw [Math.Walk.walkTree_len]; exact hjk)]
      have := ih (d + 1) (2 * p + 1) (A.split (2 ^ (k + 2)) t).2 (fun i hi => (hsp i hi).2) j hjk
      unfold cen at this
      rw [this]
      have e : (2 * p + 1 + 1) * 2 ^ k - 1 - j / 2 = (p + 1) * 2 ^ (k + 1) - 1 - j / 2 := by
        congr 2; ring
      rw [e]
    · rw [List.getD_append_right _ _ _ _ (by rw [Math.Walk.walkTree_len]; omega),
        Math.Walk.walkTree_len]
      have hin : ∀ i < 2 ^ (k + 1), (fun i => if tree then
            A.sub ((A.split (2 ^ (k + 2)) t).1 i) (A.correct (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p)
              (walkTree A n tree res zl k (d + 1) (2 * p + 1) (A.split (2 ^ (k + 2)) t).2).ret i)
            else A.add ((A.split (2 ^ (k + 2)) t).1 i) (A.correct (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p)
              (walkTree A n tree res zl k (d + 1) (2 * p + 1) (A.split (2 ^ (k + 2)) t).2).ret i)) i = -F0 i := by
        intro i hi
        have h1 := (hsp i hi).1
        have h2 := hcorr i hi
        simp only []
        set c := A.correct (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p)
          (walkTree A n tree res zl k (d + 1) (2 * p + 1) (A.split (2 ^ (k + 2)) t).2).ret i with hc
        split_ifs
        · show (exSplit (2 ^ (k + 2)) t).1 i - _ = _
          rw [h1, h2]; ring
        · show (exSplit (2 ^ (k + 2)) t).1 i + _ = _
          rw [h1, h2]; ring
      have := ih (d + 1) (2 * p) _ hin (j - 2 ^ (k + 1)) (by omega)
      unfold cen at this
      rw [this]
      have e : (2 * p + 1) * 2 ^ k - 1 - (j - 2 ^ (k + 1)) / 2 = (p + 1) * 2 ^ (k + 1) - 1 - j / 2 := by
        have : (p + 1) * 2 ^ (k + 1) = (2 * p + 1) * 2 ^ k + 2 ^ k := by ring
        rw [this]; omega
      have e2 : (j - 2 ^ (k + 1)) % 2 = j % 2 := by omega
      rw [e, e2]

/-- Standard-deviation conversions at a leaf slot. -/
theorem sigma_conv {n : ℕ} (f g : Poly n) (t : ExpandedKey) (δ : ℝ) (hδ : δ < 1) (s : ℕ)
    (h : |Math.StoredTreeGain.leafSigma t s / Math.StoredTreeGain.idealSigma f g s - 1| ≤ δ)
    (x : ℝ) :
    x ^ 2 / Math.StoredTreeGain.leafSigma t s ^ 2 ≤
        (1 / (1 - δ)) ^ 2 * (x ^ 2 / Math.StoredTreeGain.idealSigma f g s ^ 2) ∧
      x ^ 2 / Math.StoredTreeGain.idealSigma f g s ^ 2 ≤
        (1 + δ) ^ 2 * (x ^ 2 / Math.StoredTreeGain.leafSigma t s ^ 2) := by
  set a := Math.StoredTreeGain.leafSigma t s
  set b := Math.StoredTreeGain.idealSigma f g s
  have hb : b ≠ 0 := by
    intro hb0; rw [hb0, div_zero] at h; norm_num at h; linarith
  set ρ := a / b with hρ
  have ha : a = ρ * b := by rw [hρ, div_mul_cancel₀ a hb]
  obtain ⟨l1, l2⟩ := abs_le.1 h
  have hρ0 : 0 < 1 - δ := by linarith
  have hρpos : 1 - δ ≤ ρ := by linarith
  have hρp : 0 < ρ := by linarith
  have hx : 0 ≤ x ^ 2 / b ^ 2 := by positivity
  rw [ha]
  constructor
  · rw [show x ^ 2 / (ρ * b) ^ 2 = (x ^ 2 / b ^ 2) / ρ ^ 2 by rw [mul_pow]; ring,
      show (1 / (1 - δ)) ^ 2 * (x ^ 2 / b ^ 2) = (x ^ 2 / b ^ 2) / (1 - δ) ^ 2 by
        rw [div_pow, one_pow, one_div_mul_eq_div]]
    exact div_le_div_of_nonneg_left hx (by positivity) (pow_le_pow_left₀ hρ0.le hρpos 2)
  · rw [show (1 + δ) ^ 2 * (x ^ 2 / (ρ * b) ^ 2) = ((1 + δ) ^ 2 / ρ ^ 2) * (x ^ 2 / b ^ 2) by
      rw [mul_pow]; ring]
    have : 1 ≤ (1 + δ) ^ 2 / ρ ^ 2 := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_left₀ hρp.le (by linarith) 2
    exact le_mul_of_one_le_left hx this

/-- Algebra of the numerical side condition (all inputs tiny). -/
theorem perturb_alg (jI jR δ ρw : ℝ) (hjI0 : 0 ≤ jI) (hjR0 : 0 ≤ jR) (hd0 : 0 ≤ δ) (hρ0 : 0 ≤ ρw)
    (hjI : jI ≤ 1 / 10 ^ 20) (hjR : jR ≤ 1 / 10 ^ 20) (hd : δ ≤ 1 / 10 ^ 10)
    (hρ : ρw ≤ 1 / 10 ^ 10) :
    let s := Real.sqrt (jI / 4)
    let κ := s / (1 - s)
    let J := (1 + ρw) ^ 4 * (jR + jI)
    1 / (1 - δ) * (1 + δ) * Real.sqrt (2 * κ ^ 2 + (Real.sqrt (jR / 2) * (1 + κ)) ^ 2) ≤
      Real.sqrt J / (1 - Real.sqrt J) := by
  intro s κ J
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = jI / 4 := Real.sq_sqrt (by positivity)
  have hs1 : s ≤ 1 / 1000 := by
    show Real.sqrt (jI / 4) ≤ 1 / 1000
    rw [show (1 : ℝ) / 1000 = Real.sqrt ((1 / 1000) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have h1s : (1 : ℝ) - s ≠ 0 := by linarith
  have hκs : κ * (1 - s) = s := div_mul_cancel₀ s h1s
  have hκ0 : 0 ≤ κ := div_nonneg hs0 (by linarith)
  have hκ1 : κ ≤ 2 / 1000 := by
    show s / (1 - s) ≤ 2 / 1000
    rw [div_le_iff₀ (by linarith)]; linarith
  have hκsq : κ ^ 2 * (1 - s) ^ 2 = s ^ 2 := by rw [← mul_pow, hκs]
  have h1 : (998 : ℝ) / 1000 ≤ (1 - s) ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 999 / 1000) (by linarith : (999 : ℝ) / 1000 ≤ 1 - s) 2
    linarith [show ((999 : ℝ) / 1000) ^ 2 ≥ 998 / 1000 by norm_num]
  have h2 : κ ^ 2 * (998 / 1000) ≤ s ^ 2 :=
    (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans hκsq.le
  have h2κ : 2 * κ ^ 2 ≤ 101 / 100 * (jI / 2) := by linarith
  set b := Real.sqrt (jR / 2) with hb
  have hbb : b ^ 2 = jR / 2 := Real.sq_sqrt (by positivity)
  have hk2 : (1 + κ) ^ 2 ≤ 101 / 100 := by
    have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + κ) (by linarith : 1 + κ ≤ (1002 : ℝ) / 1000) 2
    linarith [show ((1002 : ℝ) / 1000) ^ 2 ≤ 101 / 100 by norm_num]
  have hβ : (b * (1 + κ)) ^ 2 ≤ 101 / 100 * (jR / 2) := by
    rw [mul_pow, hbb]
    exact (mul_le_mul_of_nonneg_left hk2 (by positivity)).trans (by linarith)
  set X := 2 * κ ^ 2 + (b * (1 + κ)) ^ 2 with hX
  have hX0 : 0 ≤ X := by positivity
  have hXJ : X ≤ 101 / 100 * ((jR + jI) / 2) := by linarith
  have hrr0 : 0 ≤ 1 / (1 - δ) * (1 + δ) := mul_nonneg (div_nonneg (by norm_num) (by linarith)) (by linarith)
  have hrr : 1 / (1 - δ) * (1 + δ) ≤ 1001 / 1000 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith)]; linarith
  have hrr2 : (1 / (1 - δ) * (1 + δ)) ^ 2 ≤ 1003 / 1000 := by
    have := pow_le_pow_left₀ hrr0 hrr 2
    linarith [show ((1001 : ℝ) / 1000) ^ 2 ≤ 1003 / 1000 by norm_num]
  have hρ4 : 1 ≤ (1 + ρw) ^ 4 := one_le_pow₀ (by linarith)
  have hρ4' : (1 + ρw) ^ 4 ≤ 2 := by
    have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + ρw) (by linarith : 1 + ρw ≤ (10001 : ℝ) / 10000) 4
    linarith [show ((10001 : ℝ) / 10000) ^ 4 ≤ 2 by norm_num]
  have hJ : jR + jI ≤ J := le_mul_of_one_le_left (by positivity) hρ4
  have hJ1 : J ≤ 1 / 2 := by
    show (1 + ρw) ^ 4 * (jR + jI) ≤ 1 / 2
    have : jR + jI ≤ 2 / 10 ^ 20 := by linarith
    calc (1 + ρw) ^ 4 * (jR + jI) ≤ 2 * (jR + jI) := mul_le_mul_of_nonneg_right hρ4' (by positivity)
      _ ≤ 1 / 2 := by linarith
  have hJ0 : 0 ≤ J := le_trans (by positivity) hJ
  have hsq0 : 0 ≤ Real.sqrt J := Real.sqrt_nonneg _
  have hsq1 : Real.sqrt J < 1 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hsJ : Real.sqrt J ≤ Real.sqrt J / (1 - Real.sqrt J) := by
    rw [le_div_iff₀ (by linarith)]
    calc Real.sqrt J * (1 - Real.sqrt J) = Real.sqrt J - Real.sqrt J * Real.sqrt J := by ring
      _ ≤ Real.sqrt J := by linarith [mul_nonneg hsq0 hsq0]
  calc 1 / (1 - δ) * (1 + δ) * Real.sqrt X = Real.sqrt ((1 / (1 - δ) * (1 + δ)) ^ 2 * X) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hrr0]
    _ ≤ Real.sqrt J := by
        apply Real.sqrt_le_sqrt
        calc (1 / (1 - δ) * (1 + δ)) ^ 2 * X ≤ 1003 / 1000 * (101 / 100 * ((jR + jI) / 2)) :=
              mul_le_mul hrr2 hXJ hX0 (by norm_num)
          _ ≤ J := by linarith
    _ ≤ Real.sqrt J / (1 - Real.sqrt J) := hsJ

/-- Numerical side condition: `r₋ r₊ √(2κ² + β'²) ≤ √M` at the certificate parameters. -/
theorem perturb_numeric (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    let P := (Cert.Online.certParams n).toParams
    let κ := Math.StoredTreeGain.kInner P
    P.rm * P.rp * Real.sqrt (2 * κ ^ 2 + (Real.sqrt (P.jRoot / 2) * (1 + κ)) ^ 2) ≤ P.k := by
  intro P κ
  have hjI0 : 0 ≤ P.jInner := by simp only [P, Cert.Online.RatParams.toParams, Cert.Online.fr]; positivity
  have hjR0 : 0 ≤ P.jRoot := by simp only [P, Cert.Online.RatParams.toParams, Cert.Online.fr]; positivity
  have hρ0 : 0 ≤ P.rhoW := by simp only [P, Cert.Online.RatParams.toParams, Cert.Online.fr]; positivity
  have hd0 : 0 ≤ P.delta := by simp only [P, Cert.Online.RatParams.toParams, Cert.Online.fr]; positivity
  have hb : P.jInner ≤ 1 / 10 ^ 20 ∧ P.jRoot ≤ 1 / 10 ^ 20 ∧ P.delta ≤ 1 / 10 ^ 10 ∧
      P.rhoW ≤ 1 / 10 ^ 10 := by
    simp only [P, Cert.Online.RatParams.toParams, Cert.Online.fr]
    rcases hn with rfl | rfl <;> norm_num [Cert.Online.certParams]
  exact perturb_alg _ _ _ _ hjI0 hjR0 hd0 hρ0 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2

theorem slotDiag_nonneg {n : ℕ} (f g : Poly n) (j : ℕ) : 0 ≤ Math.Spectrum.slotDiag f g j := by
  unfold Math.Spectrum.slotDiag
  exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

/-- The root coupling in the two quadratic forms: `Q_L((M̃ − M) R) ≤ (J_root/2) Q_R(R)`. -/
theorem quad_root_le {S : Walk.Tables} {n : ℕ} {f g F G : Poly n} {t : ExpandedKey}
    (hPV : ParamsValid S t f g F G (Cert.Online.certParams n).toParams) (htn : t.n = n)
    (hn2 : n = 2 * (n / 2)) (R1 R2 FR : WalkPoly ℝ) (h1 : ∀ i < n, R1 i = FR i)
    (h2 : ∀ i < n, R2 i = FR i) :
    Math.StoredTreeGain.quadForm f g false 0 0
        (fun i => storedRoot t R1 i - idealRoot (Math.Walk.idealTreeOf f g F G) n R2 i) ≤
      (Cert.Online.certParams n).toParams.jRoot / 2 *
        Math.StoredTreeGain.quadForm f g true 0 0 (fun i => 0 - -FR i) := by
  set P := (Cert.Online.certParams n).toParams
  set T := Math.Walk.idealTreeOf f g F G
  have hh : (2 * n) / 4 = n / 2 := by omega
  -- one term of `J_root`
  have hJ := hPV.jRoot
  unfold Math.Spectrum.rootWeightedErr at hJ
  have hTr : ∀ j, T.root j = Math.Spectrum.slotMult f g (KeyDomain.crossPoly f g F G) j := fun j => rfl
  have hterm : ∀ j < n / 2, (Math.Spectrum.slotDiag f g j / 12289) ^ 2 *
      (((t.roots.getD j 0 : ℝ) / 2 ^ 64 - (Math.Spectrum.slotMult f g (KeyDomain.crossPoly f g F G) j).re) ^ 2 +
        ((t.roots.getD (n / 2 + j) 0 : ℝ) / 2 ^ 64 -
          (Math.Spectrum.slotMult f g (KeyDomain.crossPoly f g F G) j).im) ^ 2) ≤ P.jRoot / 2 := by
    intro j hj
    have hle := Finset.single_le_sum (f := fun j => (Math.Spectrum.slotDiag f g j / Math.Spectrum.qR) ^ 2 *
      ‖(⟨(t.roots.getD j 0 : ℝ) / 2 ^ 64, (t.roots.getD (n / 2 + j) 0 : ℝ) / 2 ^ 64⟩ : ℂ)
        - Math.Spectrum.slotMult f g (KeyDomain.crossPoly f g F G) j‖ ^ 2)
      (fun i _ => by positivity) (Finset.mem_range.2 hj)
    have e : ‖(⟨(t.roots.getD j 0 : ℝ) / 2 ^ 64, (t.roots.getD (n / 2 + j) 0 : ℝ) / 2 ^ 64⟩ : ℂ)
        - Math.Spectrum.slotMult f g (KeyDomain.crossPoly f g F G) j‖ ^ 2 =
        ((t.roots.getD j 0 : ℝ) / 2 ^ 64 - (Math.Spectrum.slotMult f g (KeyDomain.crossPoly f g F G) j).re) ^ 2 +
          ((t.roots.getD (n / 2 + j) 0 : ℝ) / 2 ^ 64 -
            (Math.Spectrum.slotMult f g (KeyDomain.crossPoly f g F G) j).im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im]
      ring
    have h3 : (Math.Spectrum.slotDiag f g j / Math.Spectrum.qR) ^ 2 *
        ‖(⟨(t.roots.getD j 0 : ℝ) / 2 ^ 64, (t.roots.getD (n / 2 + j) 0 : ℝ) / 2 ^ 64⟩ : ℂ)
          - Math.Spectrum.slotMult f g (KeyDomain.crossPoly f g F G) j‖ ^ 2 ≤ P.jRoot / 2 := by
      linarith
    rw [e] at h3
    unfold Math.Spectrum.qR at h3
    exact h3
  unfold Math.StoredTreeGain.quadForm Math.StoredTreeGain.subSpec
  simp only [pow_zero, Nat.div_one, zero_add, pow_one, Nat.sub_self, zero_mul, tsub_zero]
  have hL0 : ∀ j, Math.idealLevel (Math.Spectrum.slotDiag f g) (n / 2) 0 j = Math.Spectrum.slotDiag f g j :=
    fun j => rfl
  simp only [hL0, Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add, zero_add]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hj' := Finset.mem_range.1 hj
  have hj2 : ¬ (n / 2 + j < n / 2) := by omega
  set a := Math.Spectrum.slotDiag f g j
  set dr := (t.roots.getD j 0 : ℝ) / 2 ^ 64 - (Math.Spectrum.slotMult f g (KeyDomain.crossPoly f g F G) j).re
  set di := (t.roots.getD (n / 2 + j) 0 : ℝ) / 2 ^ 64 -
    (Math.Spectrum.slotMult f g (KeyDomain.crossPoly f g F G) j).im
  set X := FR j ^ 2 + FR (n / 2 + j) ^ 2
  have key : (storedRoot t R1 j - idealRoot T n R2 j) ^ 2 +
      (storedRoot t R1 (n / 2 + j) - idealRoot T n R2 (n / 2 + j)) ^ 2 = (dr ^ 2 + di ^ 2) * X := by
    simp only [storedRoot, idealRoot, htn, slotMul, hh, hj', hj2, ↓reduceIte, Nat.add_sub_cancel_left,
      cmul, rootWord, dr, di, X, hTr]
    rw [h1 j (by omega), h1 (n / 2 + j) (by omega), h2 j (by omega), h2 (n / 2 + j) (by omega)]
    ring
  rw [key]
  have ha := slotDiag_nonneg f g j
  have hX : 0 ≤ X := by positivity
  have ht := hterm j hj'
  rcases ha.lt_or_eq with hpos | hzero
  · have ha0 : a ≠ 0 := ne_of_gt hpos
    have hapos : 0 < a := hpos
    have e : a * ((dr ^ 2 + di ^ 2) * X) = ((a / 12289) ^ 2 * (dr ^ 2 + di ^ 2)) * (12289 ^ 2 / a * X) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right ht (by positivity)
  · rw [show a = 0 from hzero.symm]; simp

/-- The algebra of the two polynomials: `‖D_R‖ ≤ κ y_R`, `‖D_L‖ ≤ κ y_L + β (‖D_R‖ + y_R)`. -/
theorem alg_combine (dR dL dLu gL iR yR yL κ β : ℝ) (hdR0 : 0 ≤ dR) (hdL0 : 0 ≤ dL)
    (hyR0 : 0 ≤ yR) (hyL0 : 0 ≤ yL) (hκ0 : 0 ≤ κ) (hβ0 : 0 ≤ β)
    (haR : dR ≤ κ * yR) (hbL : dLu ≤ κ * yL) (hg : gL ≤ β * iR) (hiR : iR ≤ dR + yR)
    (hdL : dL ≤ dLu + gL) :
    dR ^ 2 + dL ^ 2 ≤ (2 * κ ^ 2 + (β * (1 + κ)) ^ 2) * (yR ^ 2 + yL ^ 2) := by
  have h1 : β * iR ≤ β * (dR + yR) := mul_le_mul_of_nonneg_left hiR hβ0
  have h2 : β * dR ≤ β * (κ * yR) := mul_le_mul_of_nonneg_left haR hβ0
  set b := β * (1 + κ) with hb
  have hdL' : dL ≤ κ * yL + b * yR := by
    have : b * yR = β * yR + β * (κ * yR) := by rw [hb]; ring
    nlinarith
  have hR2 : dR ^ 2 ≤ κ ^ 2 * yR ^ 2 := by
    have := pow_le_pow_left₀ hdR0 haR 2
    rwa [mul_pow] at this
  have hL2 : dL ^ 2 ≤ (κ * yL + b * yR) ^ 2 := pow_le_pow_left₀ hdL0 hdL' 2
  have hcs : (κ * yL + b * yR) ^ 2 ≤ (κ ^ 2 + b ^ 2) * (yL ^ 2 + yR ^ 2) := by
    nlinarith [sq_nonneg (κ * yR - b * yL)]
  have hk : κ ^ 2 * yR ^ 2 ≤ κ ^ 2 * (yR ^ 2 + yL ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg yL]) (sq_nonneg κ)
  nlinarith

/-- The whole-walk displacement bound (center_error.tex, `‖(c̃ − c⁰)Σ̃⁻¹‖ ≤ √M ‖(z − c̃)Σ̃⁻¹‖`). -/
theorem stored_ideal_close {xof : Expand.Xof} {tabs : Expand.Tables} {Pw : ℕ → ℤ}
    {S : Walk.Tables} {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n}
    {h : Fin n → ℕ} {t : ExpandedKey}
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Walk.Target) (z : Walk.History) :
    Real.sqrt (∑ i ∈ Finset.range (2 * n),
      ((Walk.cStored S t tg z).getD i 0 -
        (Walk.cIdeal (Math.Walk.idealTreeOf f g F G) n tg z).getD i 0) ^ 2 /
        Walk.storedSigma t i ^ 2) ≤
    (Cert.Online.certParams n).toParams.k * Real.sqrt (∑ i ∈ Finset.range (2 * n),
      ((z i : ℝ) - (Walk.cStored S t tg z).getD i 0) ^ 2 / Walk.storedSigma t i ^ 2) := by
  set P := (Cert.Online.certParams n).toParams with hPdef
  have hPV : ParamsValid S t f g F G P := certParams_valid hS
  have hG : Math.StoredTreeGain.GainParams S t f g F G P := Math.StoredTreeGain.certParams_gainParams hS
  have hdeg : n = 512 ∨ n = 1024 := hS.key.deg
  obtain ⟨hlogP, hlogt⟩ := hPV.logn
  have htn : t.n = n := by unfold ExpandedKey.n; rw [hlogt, hlogP]
  obtain ⟨K, hK⟩ : ∃ K, P.logn = K + 1 := by
    refine ⟨P.logn - 1, ?_⟩
    rcases Nat.eq_zero_or_pos P.logn with h0 | h0
    · rw [h0] at hlogP; simp at hlogP; omega
    · omega
  have hm : 2 ^ (K + 1) = n := by rw [← hK]; exact hlogP
  have hlog2 : K + 1 + 0 = Nat.log2 n := by rw [← hm, Nat.log2_two_pow]
  have hN2 : n / 2 = 2 ^ K := (Math.Walk.mw_leafLevel K n hm.symm).2
  have hn2 : n = 2 * 2 ^ K := by rw [← hm, pow_succ]; ring
  have hn2' : n = 2 * (n / 2) := by omega
  obtain ⟨hδ0, hδ1⟩ := hG.delta_lt
  have hnum := perturb_numeric n hdeg
  set κ := Math.StoredTreeGain.kInner P with hκ
  have hκ0 : 0 ≤ κ := by
    obtain ⟨hj0, hj1⟩ := hG.jInner_lt
    have hs : Real.sqrt (P.jInner / 4) < 1 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
    exact div_nonneg (Real.sqrt_nonneg _) (by linarith)
  set β := Real.sqrt (P.jRoot / 2) with hβ
  have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
  have hjR0 : 0 ≤ P.jRoot := by simp only [P, Cert.Online.RatParams.toParams, Cert.Online.fr]; positivity
  have hσsig : 0 ≤ Math.sigmaSig n := by unfold Math.sigmaSig; positivity
  -- notation for the runs
  let T := Math.Walk.idealTreeOf f g F G
  let zl : History := fun s => z (n + s)
  let FR := Math.Walk.fourierReturn n tg.a1 z K 0
  let FL := Math.Walk.fourierReturn n tg.a0 zl K 0
  let σ0 := Math.StoredTreeGain.idealSigma f g
  have len : ∀ (A : Arith ℝ) (tree : Bool) (res : ℕ → ℤ) (zz : History) (tin : WalkPoly ℝ),
      (walkTree A n tree res zz K 0 0 tin).visits.length = n := by
    intros; rw [Math.Walk.walkTree_len, hm]
  have sltR : ∀ (A : Arith ℝ) (tin : WalkPoly ℝ) (j : ℕ), j < n →
      slt (walkTree A n true tg.a1 z K 0 0 tin) j = n / 2 + (2 ^ K - 1 - j / 2) := by
    intro A tin j hj; unfold slt; rw [walkTree_slot _ _ _ _ _ _ _ _ _ (by omega)]; simp
  have sltL : ∀ (A : Arith ℝ) (tin : WalkPoly ℝ) (j : ℕ), j < n →
      slt (walkTree A n false tg.a0 zl K 0 0 tin) j = 2 ^ K - 1 - j / 2 := by
    intro A tin j hj; unfold slt; rw [walkTree_slot _ _ _ _ _ _ _ _ _ (by omega)]; simp
  have zR : ∀ (W : ℕ → ℕ → ℕ → ℕ → ℝ × ℝ) (rm : WalkPoly ℝ → WalkPoly ℝ) (j : ℕ), j < n →
      cen (walkTree (exactArith (fun m d p r => slotMul m (W m d p) r) rm) n true tg.a1 z K 0 0
        (fun i => -FR i)) j = z j := by
    intro W rm j hj
    rw [negF_run W rm n true tg.a1 z K 0 0 _ (fun i _ => rfl) j (by omega)]
    have : 2 * (n / 2 - 1 - ((0 + 1) * 2 ^ K - 1 - j / 2)) + j % 2 = j := by omega
    rw [this]
  have zL : ∀ (W : ℕ → ℕ → ℕ → ℕ → ℝ × ℝ) (rm : WalkPoly ℝ → WalkPoly ℝ) (j : ℕ), j < n →
      cen (walkTree (exactArith (fun m d p r => slotMul m (W m d p) r) rm) n false tg.a0 zl K 0 0
        (fun i => -FL i)) j = z (n + j) := by
    intro W rm j hj
    rw [negF_run W rm n false tg.a0 zl K 0 0 _ (fun i _ => rfl) j (by omega)]
    have : 2 * (n / 2 - 1 - ((0 + 1) * 2 ^ K - 1 - j / 2)) + j % 2 = j := by omega
    rw [this]
  have zRs : ∀ j < n, cen (walkTree (storedArith S t) n true tg.a1 z K 0 0 (fun i => -FR i)) j = z j :=
    fun j hj => zR (storedMult S t) (storedRoot t) j hj
  have zRi : ∀ j < n, cen (walkTree (idealArith T n) n true tg.a1 z K 0 0 (fun i => -FR i)) j = z j :=
    fun j hj => zR (idealMult T) (idealRoot T n) j hj
  have zLs : ∀ j < n, cen (walkTree (storedArith S t) n false tg.a0 zl K 0 0 (fun i => -FL i)) j = z (n + j) :=
    fun j hj => zL (storedMult S t) (storedRoot t) j hj
  have zLi : ∀ j < n, cen (walkTree (idealArith T n) n false tg.a0 zl K 0 0 (fun i => -FL i)) j = z (n + j) :=
    fun j hj => zL (idealMult T) (idealRoot T n) j hj
  -- runs
  let SR := walkTree (storedArith S t) n true tg.a1 z K 0 0 (fun _ => 0)
  let IR := walkTree (idealArith T n) n true tg.a1 z K 0 0 (fun _ => 0)
  let u := storedRoot t SR.ret
  let w := idealRoot T n IR.ret
  let SL := walkTree (storedArith S t) n false tg.a0 zl K 0 0 u
  let IL := walkTree (idealArith T n) n false tg.a0 zl K 0 0 w
  let ILu := walkTree (idealArith T n) n false tg.a0 zl K 0 0 u
  -- (a) right polynomial
  have a1 := Math.StoredTreeGain.stored_shift_close hS P hG tg.a1 true K 0 0 hlog2 (by norm_num) z
    (fun _ => 0) (fun i => -FR i)
  rw [shiftDist_eq _ _ _ _ _ n (len _ _ _ _ _) (len _ _ _ _ _) (len _ _ _ _ _) (len _ _ _ _ _),
    centerDiffBy_eq _ _ _ n (len _ _ _ _ _) (len _ _ _ _ _)] at a1
  set dR := Real.sqrt (∑ j ∈ Finset.range n, (cen SR j - cen IR j) ^ 2 / σ0 (slt SR j) ^ 2) with hdR
  set yR := Real.sqrt (∑ j ∈ Finset.range n, (cen SR j - z j) ^ 2 / σ0 (slt SR j) ^ 2) with hyR
  have haR : dR ≤ κ * yR := by
    have e1 : ∀ j ∈ Finset.range n,
        ((cen SR j - cen (walkTree (storedArith S t) n true tg.a1 z K 0 0 (fun i => -FR i)) j) -
          (cen IR j - cen (walkTree (idealArith T n) n true tg.a1 z K 0 0 (fun i => -FR i)) j)) ^ 2 /
            σ0 (slt SR j) ^ 2 = (cen SR j - cen IR j) ^ 2 / σ0 (slt SR j) ^ 2 := by
      intro j hj
      rw [zRs j (Finset.mem_range.1 hj),
        zRi j (Finset.mem_range.1 hj)]
      ring
    have e2 : ∀ j ∈ Finset.range n,
        (cen SR j - cen (walkTree (storedArith S t) n true tg.a1 z K 0 0 (fun i => -FR i)) j) ^ 2 /
            σ0 (slt SR j) ^ 2 = (cen SR j - z j) ^ 2 / σ0 (slt SR j) ^ 2 := by
      intro j hj
      rw [zRs j (Finset.mem_range.1 hj)]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2] at a1
    exact a1
  -- (b) left polynomial at the common input `u`
  have b1 := Math.StoredTreeGain.stored_shift_close hS P hG tg.a0 false K 0 0 hlog2 (by norm_num) zl
    u (fun i => -FL i)
  rw [shiftDist_eq _ _ _ _ _ n (len _ _ _ _ _) (len _ _ _ _ _) (len _ _ _ _ _) (len _ _ _ _ _),
    centerDiffBy_eq _ _ _ n (len _ _ _ _ _) (len _ _ _ _ _)] at b1
  set dLu := Real.sqrt (∑ j ∈ Finset.range n, (cen SL j - cen ILu j) ^ 2 / σ0 (slt SL j) ^ 2) with hdLu
  set yL := Real.sqrt (∑ j ∈ Finset.range n, (cen SL j - z (n + j)) ^ 2 / σ0 (slt SL j) ^ 2) with hyL
  have hbL : dLu ≤ κ * yL := by
    have e1 : ∀ j ∈ Finset.range n,
        ((cen SL j - cen (walkTree (storedArith S t) n false tg.a0 zl K 0 0 (fun i => -FL i)) j) -
          (cen ILu j - cen (walkTree (idealArith T n) n false tg.a0 zl K 0 0 (fun i => -FL i)) j)) ^ 2 /
            σ0 (slt SL j) ^ 2 = (cen SL j - cen ILu j) ^ 2 / σ0 (slt SL j) ^ 2 := by
      intro j hj
      rw [zLs j (Finset.mem_range.1 hj),
        zLi j (Finset.mem_range.1 hj)]
      ring
    have e2 : ∀ j ∈ Finset.range n,
        (cen SL j - cen (walkTree (storedArith S t) n false tg.a0 zl K 0 0 (fun i => -FL i)) j) ^ 2 /
            σ0 (slt SL j) ^ 2 = (cen SL j - z (n + j)) ^ 2 / σ0 (slt SL j) ^ 2 := by
      intro j hj
      rw [zLs j (Finset.mem_range.1 hj)]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2] at b1
    exact b1
  -- (c), (d) ideal energies
  have c1 := Math.StoredTreeGain.ideal_energy hS tg.a0 false K 0 0 hlog2 (by norm_num) zl u w
  rw [centerDiffBy_eq _ _ _ n (len _ _ _ _ _) (len _ _ _ _ _)] at c1
  have d1 := Math.StoredTreeGain.ideal_energy hS tg.a1 true K 0 0 hlog2 (by norm_num) z
    (fun _ => 0) (fun i => -FR i)
  rw [centerDiffBy_eq _ _ _ n (len _ _ _ _ _) (len _ _ _ _ _)] at d1
  have hRret : ∀ i < n, SR.ret i = FR i := fun i hi => by
    have := Math.Walk.walk_return_cancellation (storedCorrect S t) (storedRoot t) n true tg.a1 z K 0 0
      (fun _ => 0) i (by omega)
    rw [zero_add] at this
    exact this
  have hIret : ∀ i < n, IR.ret i = FR i := fun i hi => by
    have := Math.Walk.walk_return_cancellation (idealCorrect T) (idealRoot T n) n true tg.a1 z K 0 0
      (fun _ => 0) i (by omega)
    rw [zero_add] at this
    exact this
  have e1 := quad_root_le hPV htn hn2' SR.ret IR.ret FR hRret hIret
  -- the ideal right distance to the history
  set iR := Real.sqrt (∑ j ∈ Finset.range n,
      (cen IR j - cen (walkTree (idealArith T n) n true tg.a1 z K 0 0 (fun i => -FR i)) j) ^ 2 /
        σ0 (slt IR j) ^ 2) with hiR
  have hiR_le : iR ≤ dR + yR := by
    have e : ∀ j ∈ Finset.range n,
        (cen IR j - cen (walkTree (idealArith T n) n true tg.a1 z K 0 0 (fun i => -FR i)) j) ^ 2 /
          σ0 (slt IR j) ^ 2 = ((cen IR j - cen SR j) + (cen SR j - z j)) ^ 2 / σ0 (slt SR j) ^ 2 := by
      intro j hj
      rw [zRi j (Finset.mem_range.1 hj),
        sltR _ _ j (Finset.mem_range.1 hj), sltR _ _ j (Finset.mem_range.1 hj)]
      ring_nf
    rw [hiR, Finset.sum_congr rfl e]
    refine (mink_div n (fun j => σ0 (slt SR j)) _ _).trans (le_of_eq ?_)
    congr 2
    apply Finset.sum_congr rfl; intro j _; ring
  -- (g) the root coupling
  set gL := Real.sqrt (∑ j ∈ Finset.range n, (cen ILu j - cen IL j) ^ 2 / σ0 (slt ILu j) ^ 2) with hgL
  have hgL_le : gL ≤ β * iR := by
    have hc1 : gL = Real.sqrt (Math.StoredTreeGain.quadForm f g false 0 0 (fun i => u i - w i)) /
        Math.sigmaSig n := c1
    have hd1 : iR = Real.sqrt (Math.StoredTreeGain.quadForm f g true 0 0 (fun i => 0 - -FR i)) /
        Math.sigmaSig n := d1
    rw [hc1, hd1, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hσsig
    rw [hβ, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt e1
  -- (h) left distance
  set dL := Real.sqrt (∑ j ∈ Finset.range n, (cen SL j - cen IL j) ^ 2 / σ0 (slt SL j) ^ 2) with hdL
  have hdL_le : dL ≤ dLu + gL := by
    have e : ∀ j ∈ Finset.range n, (cen ILu j - cen IL j) ^ 2 / σ0 (slt ILu j) ^ 2 =
        (cen ILu j - cen IL j) ^ 2 / σ0 (slt SL j) ^ 2 := by
      intro j hj
      rw [sltL _ _ j (Finset.mem_range.1 hj), sltL _ _ j (Finset.mem_range.1 hj)]
    rw [hgL, Finset.sum_congr rfl e]
    have := mink_div n (fun j => σ0 (slt SL j)) (fun j => cen SL j - cen ILu j)
      (fun j => cen ILu j - cen IL j)
    simp only [sub_add_sub_cancel] at this
    exact this
  -- (i) both polynomials
  have hdR0 : 0 ≤ dR := Real.sqrt_nonneg _
  have hdL0 : 0 ≤ dL := Real.sqrt_nonneg _
  have hyR0 : 0 ≤ yR := Real.sqrt_nonneg _
  have hyL0 : 0 ≤ yL := Real.sqrt_nonneg _
  have hsq : dR ^ 2 + dL ^ 2 ≤ (2 * κ ^ 2 + (β * (1 + κ)) ^ 2) * (yR ^ 2 + yL ^ 2) :=
    alg_combine dR dL dLu gL iR yR yL κ β hdR0 hdL0 hyR0 hyL0 hκ0 hβ0 haR hbL hgL_le hiR_le hdL_le
  -- (j) the global sums, in stored standard deviations
  have hwR : (walk (storedArith S t) n tg z).right = SR := walk_right_eq _ hm tg z
  have hwL : (walk (storedArith S t) n tg z).left = SL := by
    rw [walk_left_eq _ hm tg z]
    show walkTree (storedArith S t) n false tg.a0 zl K 0 0
      (storedRoot t (walk (storedArith S t) n tg z).right.ret) = SL
    rw [hwR]
  have hiwR : (walk (idealArith T n) n tg z).right = IR := walk_right_eq _ hm tg z
  have hiwL : (walk (idealArith T n) n tg z).left = IL := by
    rw [walk_left_eq _ hm tg z]
    show walkTree (idealArith T n) n false tg.a0 zl K 0 0
      (idealRoot T n (walk (idealArith T n) n tg z).right.ret) = IL
    rw [hiwR]
  have cIdeal_r : ∀ j < n, (Walk.cIdeal T n tg z).getD j 0 = cen IR j := by
    intro j hj; unfold Walk.cIdeal cen
    rw [walk_centers_getD _ n (walk_right_len _ hm tg z) (walk_left_len _ hm tg z) 0 j (by omega),
      if_pos hj, hiwR]
  have cIdeal_l : ∀ j < n, (Walk.cIdeal T n tg z).getD (n + j) 0 = cen IL j := by
    intro j hj; unfold Walk.cIdeal cen
    rw [walk_centers_getD _ n (walk_right_len _ hm tg z) (walk_left_len _ hm tg z) 0 (n + j)
      (by omega), if_neg (by omega), Nat.add_sub_cancel_left, hiwL]
  have cS_r : ∀ j < n, (Walk.cStored S t tg z).getD j 0 = cen SR j := by
    intro j hj; rw [cStored_right htn hm tg z j hj, hwR]; rfl
  have cS_l : ∀ j < n, (Walk.cStored S t tg z).getD (n + j) 0 = cen SL j := by
    intro j hj; rw [cStored_left htn hm tg z j hj, hwL]; rfl
  have sig_r : ∀ j < n, Walk.storedSigma t j = Math.StoredTreeGain.leafSigma t (slt SR j) := by
    intro j hj
    unfold Walk.storedSigma Math.StoredTreeGain.leafSigma
    rw [htn, ← walk_right_slot (storedArith S t) hm tg z ⟨0, 0, 0⟩ j hj, hwR]; rfl
  have sig_l : ∀ j < n, Walk.storedSigma t (n + j) = Math.StoredTreeGain.leafSigma t (slt SL j) := by
    intro j hj
    unfold Walk.storedSigma Math.StoredTreeGain.leafSigma
    rw [htn, ← walk_left_slot (storedArith S t) hm tg z ⟨0, 0, 0⟩ j hj, hwL]; rfl
  have slotR_lt : ∀ j < n, slt SR j < n := fun j hj => by rw [sltR _ _ j hj]; omega
  have slotL_lt : ∀ j < n, slt SL j < n := fun j hj => by rw [sltL _ _ j hj]; omega
  have slotIR : ∀ j < n, slt IR j = slt SR j := fun j hj => by rw [sltR _ _ j hj, sltR _ _ j hj]
  have hconv := fun s (hs : s < n) => sigma_conv f g t P.delta (by linarith) s (hG.delta s hs)
  set LHS := ∑ i ∈ Finset.range (2 * n),
      ((Walk.cStored S t tg z).getD i 0 - (Walk.cIdeal T n tg z).getD i 0) ^ 2 / Walk.storedSigma t i ^ 2
    with hLHS
  set RHS := ∑ i ∈ Finset.range (2 * n),
      ((z i : ℝ) - (Walk.cStored S t tg z).getD i 0) ^ 2 / Walk.storedSigma t i ^ 2 with hRHS
  have hdR2 : dR ^ 2 = ∑ j ∈ Finset.range n, (cen SR j - cen IR j) ^ 2 / σ0 (slt SR j) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun j _ => by positivity)
  have hdL2 : dL ^ 2 = ∑ j ∈ Finset.range n, (cen SL j - cen IL j) ^ 2 / σ0 (slt SL j) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun j _ => by positivity)
  have hyR2 : yR ^ 2 = ∑ j ∈ Finset.range n, (cen SR j - z j) ^ 2 / σ0 (slt SR j) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun j _ => by positivity)
  have hyL2 : yL ^ 2 = ∑ j ∈ Finset.range n, (cen SL j - z (n + j)) ^ 2 / σ0 (slt SL j) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun j _ => by positivity)
  have hL : LHS ≤ P.rm ^ 2 * (dR ^ 2 + dL ^ 2) := by
    rw [hLHS, two_mul, Finset.sum_range_add, hdR2, hdL2, mul_add, Finset.mul_sum, Finset.mul_sum]
    apply add_le_add
    · apply Finset.sum_le_sum; intro j hj
      have hj' := Finset.mem_range.1 hj
      rw [cS_r j hj', show (Walk.cIdeal T n tg z).getD j 0 = cen IR j from cIdeal_r j hj', sig_r j hj']
      exact (hconv _ (slotR_lt j hj') _).1
    · apply Finset.sum_le_sum; intro j hj
      have hj' := Finset.mem_range.1 hj
      rw [cS_l j hj', show (Walk.cIdeal T n tg z).getD (n + j) 0 = cen IL j from cIdeal_l j hj',
        sig_l j hj']
      exact (hconv _ (slotL_lt j hj') _).1
  have hR : yR ^ 2 + yL ^ 2 ≤ P.rp ^ 2 * RHS := by
    rw [hRHS, two_mul, Finset.sum_range_add, hyR2, hyL2, mul_add, Finset.mul_sum, Finset.mul_sum]
    apply add_le_add
    · apply Finset.sum_le_sum; intro j hj
      have hj' := Finset.mem_range.1 hj
      rw [cS_r j hj', sig_r j hj', show ((z j : ℝ) - cen SR j) ^ 2 = (cen SR j - z j) ^ 2 by ring]
      exact (hconv _ (slotR_lt j hj') _).2
    · apply Finset.sum_le_sum; intro j hj
      have hj' := Finset.mem_range.1 hj
      rw [cS_l j hj', sig_l j hj', show ((z (n + j) : ℝ) - cen SL j) ^ 2 = (cen SL j - z (n + j)) ^ 2 by ring]
      exact (hconv _ (slotL_lt j hj') _).2
  -- (k) final
  have hRHS0 : 0 ≤ RHS := Finset.sum_nonneg fun i _ => by positivity
  set X := 2 * κ ^ 2 + (β * (1 + κ)) ^ 2 with hX
  have hX0 : 0 ≤ X := by positivity
  have hrm0 : 0 ≤ P.rm := by unfold Cert.Online.Params.rm; exact div_nonneg (by norm_num) (by linarith)
  have hrp0 : 0 ≤ P.rp := by unfold Cert.Online.Params.rp; linarith
  have hfin : LHS ≤ (P.rm * P.rp * Real.sqrt X) ^ 2 * RHS := by
    rw [mul_pow, Real.sq_sqrt hX0, mul_pow]
    calc LHS ≤ P.rm ^ 2 * (dR ^ 2 + dL ^ 2) := hL
      _ ≤ P.rm ^ 2 * (X * (yR ^ 2 + yL ^ 2)) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ ≤ P.rm ^ 2 * (X * (P.rp ^ 2 * RHS)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR hX0) (by positivity)
      _ = P.rm ^ 2 * P.rp ^ 2 * X * RHS := by ring
  have hc0 : 0 ≤ P.rm * P.rp * Real.sqrt X := by positivity
  calc Real.sqrt LHS ≤ Real.sqrt ((P.rm * P.rp * Real.sqrt X) ^ 2 * RHS) := Real.sqrt_le_sqrt hfin
    _ = P.rm * P.rp * Real.sqrt X * Real.sqrt RHS := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hc0]
    _ ≤ P.k * Real.sqrt RHS := mul_le_mul_of_nonneg_right hnum (Real.sqrt_nonneg _)

/-! ### 8. Assembly -/

theorem wnorm_zero (m : ℕ) : wnorm m (fun _ => 0) = 0 := by
  simp [wnorm, wnormR, toR]

theorem scale_abs (c : ℝ) : Pair.scale c Pair.absolute = (c, 0) := by
  simp [Pair.scale, Pair.absolute]

theorem coord0_pair {m : ℕ} : (Expr.coord (0 : Fin (m + 1))).pair = Pair.absolute := by
  simp [Expr.pair]

set_option maxHeartbeats 1000000 in
/-- The main obligation, in unfolded form (`Math.CenterError.center_error_circuit`). -/
theorem circuit_main {xof : Expand.Xof} {tabs : Expand.Tables} {Pw : ℕ → ℤ}
    {S : Walk.Tables} {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n}
    {h : Fin n → ℕ} {t : ExpandedKey}
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) :
    ∃ e : Expr (2 * n), e.WF ∧
      e.pair.1 ≤ (Cert.Online.total (Cert.Online.certParams n).toParams).1 ∧
      e.pair.2 ≤ (Cert.Online.total (Cert.Online.certParams n).toParams).2 ∧
      ∀ (tg : Walk.Target) (z : Walk.History),
        Real.sqrt (∑ i ∈ Finset.range (2 * n),
          (((Walk.cFx S t tg z).getD i 0 : ℝ) / 2 ^ 64 -
            (Walk.cIdeal (Math.Walk.idealTreeOf f g F G) n tg z).getD i 0) ^ 2 /
            Walk.storedSigma t i ^ 2) ≤
        e.eval (Fin.cons 1 (fun i : Fin (2 * n) => Walk.stdResidual S t tg z i)) := by
  set P := (Cert.Online.certParams n).toParams with hPdef
  have hP : ParamsValid S t f g F G P := certParams_valid hS
  have hdeg : n = 512 ∨ n = 1024 := hS.key.deg
  obtain ⟨hlogP, hlogt⟩ := hP.logn
  have htn : t.n = n := by unfold ExpandedKey.n; rw [hlogt, hlogP]
  obtain ⟨K, hK⟩ : ∃ K, P.logn = K + 1 := by
    refine ⟨P.logn - 1, ?_⟩
    rcases Nat.eq_zero_or_pos P.logn with h0 | h0
    · rw [h0] at hlogP; simp at hlogP; omega
    · omega
  have hm : 2 ^ (K + 1) = n := by rw [← hK]; exact hlogP
  have hlog2 : K + 1 + 0 = Nat.log2 n := by rw [← hm, Nat.log2_two_pow]
  have hLL : leafLevel n = K := (Math.Walk.mw_leafLevel K n hm.symm).1
  have hN2 : n / 2 = 2 ^ K := (Math.Walk.mw_leafLevel K n hm.symm).2
  have hn2 : n = 2 * (n / 2) := by rw [hN2, ← hm, pow_succ]; ring
  have h2K : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  -- numerical facts about the certificate parameters
  obtain ⟨hJ1, hδ0, hδ1, he0, heS, hom⟩ := hP.small
  have hc : Cert.Online.check (Cert.Online.certParams n) (Cert.Online.targets n).1
      (Cert.Online.targets n).2.1 (Cert.Online.targets n).2.2 = true := by
    rcases hdeg with h5 | h5 <;> rw [h5]
    · exact Cert.Online.check_concrete_512
    · exact Cert.Online.check_concrete_1024
  obtain ⟨-, -, hJ, -, -, -, -, -⟩ := Cert.Online.check_sound _ _ _ _ hc
  have hJ0 : 0 ≤ P.J := by
    simp only [P, Cert.Online.Params.J, Cert.Online.RatParams.toParams, Cert.Online.fr]
    positivity
  have hJs : P.J ≤ 1 / 2 ^ 88 := by
    refine hJ.trans ?_
    rcases hdeg with h5 | h5 <;> rw [h5] <;> norm_num [Cert.Online.targets, Cert.Online.fr]
  have hsq : Real.sqrt P.J ≤ 1 / 4 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  have hsq0 : 0 ≤ Real.sqrt P.J := Real.sqrt_nonneg _
  have hk0 : 0 ≤ P.k := div_nonneg hsq0 (by linarith)
  have hk1 : P.k ≤ 1 / 3 := by
    unfold Cert.Online.Params.k
    rw [div_le_iff₀ (by linarith)]; linarith
  have h1k : 0 < 1 - P.k := by linarith
  have hws : 0 < P.ws := by
    rw [hP.ws]; exact_mod_cast (by cases Spec.Tree.treeDegree n <;> simp [Spec.Tree.isigmaScale])
  have hsig : 0 < P.sig := by unfold Cert.Online.Params.sig; positivity
  have hrp : 1 ≤ P.rp := by unfold Cert.Online.Params.rp; linarith
  have hrm : 1 ≤ P.rm := by
    unfold Cert.Online.Params.rm; rw [le_div_iff₀ (by linarith)]; linarith
  have hrprm : 1 ≤ P.rp * P.rm := by nlinarith
  have hgain : ∀ m, 0 ≤ P.gain m := fun m =>
    div_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (le_of_lt (mul_pos hsig h1k))
  have hret : ∀ m, 0 ≤ P.retGain m := fun m => by
    unfold Cert.Online.Params.retGain
    have := hsig.le
    have : 0 ≤ P.rp := by linarith
    have : 0 ≤ 1 + P.k := by linarith
    positivity
  have hell : ∀ m, 0 ≤ P.ell m := fun m => by
    unfold Cert.Online.Params.ell; positivity
  have hslopes := subtree_slopes_nonneg P hom hell hgain hret (K + 1)
  have hc0 : 0 ≤ P.sqrtC := by
    simp only [P, Cert.Online.RatParams.toParams, Cert.Online.fr]; positivity
  -- the bounding expressions, chosen before the target and the history
  obtain ⟨eU0, eV0, eρ0, -, hVwf, hρwf, -, -, hV1, hV2, hρ1, hρ2, hRb⟩ :=
    subtree_bounds hS P hP true K 0 0 hlog2 (by norm_num)
  obtain ⟨eU1, eV1, eL0, -, -, hLwf, -, -, -, -, hL1, hL2, hLb⟩ :=
    subtree_bounds hS P hP false K 0 0 hlog2 (by norm_num)
  obtain ⟨eT0, hTwf, hT1, hT2, hTb⟩ := top_left_input hS P hP
  set st := Cert.Online.subtree P (K + 1) with hst
  have hle0 : 2 ^ (K + 1) + 0 ≤ 2 * n := by omega
  have hleN : 2 ^ (K + 1) + n ≤ 2 * n := by omega
  have hleT : n + 0 ≤ 2 * n := by omega
  set jR : Fin (2 ^ (K + 1) + 1) := ⟨1, by omega⟩ with hjR
  set jT : Fin (n + 1) := ⟨1, by omega⟩ with hjT
  have hjR0 : jR ≠ 0 := by intro e; have := congrArg Fin.val e; simp [jR] at this
  have hjT0 : jT ≠ 0 := by intro e; have := congrArg Fin.val e; simp [jT] at this
  set eR := emap (shiftC 0 hle0) (pad jR eρ0 st.center.base) with heR
  set eL := emap (shiftC n hleN) (pad jR eL0 st.center.base) with heL
  set eV := emap (shiftC 0 hle0) (pad jR eV0 st.err.base) with heV
  set eT := emap (shiftC 0 hleT) (pad jT eT0 (topLeftPair P)) with heT
  set eE : Expr (2 * n) := Expr.energy (List.finRange (2 * n)) with heE
  set gn := P.gain (2 ^ P.logn) with hgn
  set d0 := Real.sqrt 2 * P.e0 with hd0
  set chi2 := P.rm * P.sqrtC / (P.sig * (1 - P.k)) with hchi2
  set rootE : Expr (2 * n) := .add (.scale (chi2 + d0 * gn) eV) (.scale (2 * Cert.Online.uR * gn) (.coord 0))
    with hrootE
  set leftE : Expr (2 * n) := .add (.scale st.center.slope eT) eL with hleftE
  set rndE : Expr (2 * n) := .hyp eR (.add leftE rootE) with hrndE
  set e : Expr (2 * n) := .scale (P.rp * P.rm) (.add (.scale P.k eE) (.scale (1 + P.k) rndE)) with he
  have hpair : e.pair = Cert.Online.total P := by
    have hE : eE.pair = Pair.energy (2 * n) := by
      rw [heE, Math.ErrorCircuit.energy_pair, List.length_finRange]
    simp only [he, hrndE, hleftE, hrootE, heR, heL, heV, heT, Expr.pair, emap_shift_pair,
      pad_pair _ hjR0, pad_pair _ hjT0, hE, coord0_pair, scale_abs]
    simp only [Cert.Online.total, topLeftPair, hgn, hK, hm, hst, hchi2, hd0, ite_true, scale_abs]
  have hd00 : 0 ≤ d0 := by positivity
  have hchi0 : 0 ≤ chi2 := div_nonneg (mul_nonneg (by linarith) hc0) (le_of_lt (mul_pos hsig h1k))
  have hgn0 : 0 ≤ gn := hgain _
  have hu0 : 0 ≤ Cert.Online.uR := by unfold Cert.Online.uR; positivity
  have hWF : e.WF := by
    have wR : eR.WF := emap_WF _ _ (pad_WF _ _ _ hρwf hρ1 hρ2)
    have wL : eL.WF := emap_WF _ _ (pad_WF _ _ _ hLwf hL1 hL2)
    have wV : eV.WF := emap_WF _ _ (pad_WF _ _ _ hVwf hV1 hV2)
    have wT : eT.WF := emap_WF _ _ (pad_WF _ _ _ hTwf hT1 hT2)
    exact ⟨by linarith, ⟨hk0, Math.ErrorCircuit.energy_WF _⟩, by linarith,
      ⟨wR, ⟨⟨hslopes.2.2, wT⟩, wL⟩, ⟨⟨by positivity, wV⟩, ⟨by positivity, trivial⟩⟩⟩⟩
  refine ⟨e, hWF, by rw [hpair], by rw [hpair], ?_⟩
  intro tg z
  show _ ≤ e.eval (gcoords S t n tg z)
  have hG := Math.StoredTreeGain.certParams_gainParams hS
  have hzero : toR (fun _ => (0 : ℤ)) = fun _ => (0 : ℝ) := by funext i; simp [toR]
  have hAR : (walk (fxArith S t) n tg z).right =
      walkTree (fxArith S t) n true tg.a1 z K 0 0 (fun _ => 0) := walk_right_eq _ hm tg z
  have hBR : (walk (storedArith S t) n tg z).right =
      walkTree (storedArith S t) n true tg.a1 z K 0 0 (toR fun _ => 0) := by
    rw [hzero]; exact walk_right_eq _ hm tg z
  have hAL := walk_left_eq (fxArith S t) hm tg z
  have hBL := walk_left_eq (storedArith S t) hm tg z
  have hla : (walk (fxArith S t) n tg z).leftIn =
      fxRootMul t (walk (fxArith S t) n tg z).right.ret := rfl
  have hlb : (walk (storedArith S t) n tg z).leftIn =
      storedRoot t (walk (storedArith S t) n tg z).right.ret := rfl
  -- subtree bounds (right from the zero input, left from the fixed-point input)
  obtain ⟨-, hVR, hρR⟩ := hRb tg.a1 (fun _ => 0) z
  rw [wnorm_zero, mul_zero, zero_add] at hVR hρR
  rw [← hAR, ← hBR] at hVR hρR
  obtain ⟨-, -, hρL⟩ := hLb tg.a0 (walk (fxArith S t) n tg z).leftIn (fun s => z (n + s))
  rw [← hAL] at hρL
  have cR := coords_right (S := S) htn hm tg z (2 ^ (K + 1)) (by omega) hle0
  have cRn := coords_right (S := S) htn hm tg z n le_rfl hleT
  have cL := coords_left (S := S) htn hm tg z (2 ^ (K + 1)) (by omega) hleN
  have vR : subCenterErr t (walk (fxArith S t) n tg z).right (walk (storedArith S t) n tg z).right ≤
      eR.eval (gcoords S t n tg z) := by
    rw [heR, emap_eval, ← cR]; exact hρR.trans (pad_eval_ge _ _ _ hρ1 hρ2 _)
  have vV : wdist n (walk (fxArith S t) n tg z).right.ret (walk (storedArith S t) n tg z).right.ret ≤
      eV.eval (gcoords S t n tg z) := by
    have e1 : wdist n (walk (fxArith S t) n tg z).right.ret (walk (storedArith S t) n tg z).right.ret =
        wdist (2 ^ (K + 1)) (walk (fxArith S t) n tg z).right.ret
          (walk (storedArith S t) n tg z).right.ret := by rw [hm]
    rw [e1, heV, emap_eval, ← cR]; exact hVR.trans (pad_eval_ge _ _ _ hV1 hV2 _)
  have vT : wnorm n (walk (fxArith S t) n tg z).leftIn ≤ eT.eval (gcoords S t n tg z) := by
    refine (hTb tg z).trans ?_
    rw [heT, emap_eval, ← cRn]; exact pad_eval_ge _ _ _ hT1 hT2 _
  set BL' := walkTree (storedArith S t) n false tg.a0 (fun s => z (n + s)) K 0 0
    (toR (walk (fxArith S t) n tg z).leftIn) with hBL'
  have vL : subCenterErr t (walk (fxArith S t) n tg z).left BL' ≤
      st.center.slope * eT.eval (gcoords S t n tg z) + eL.eval (gcoords S t n tg z) := by
    have ew : wnorm (2 ^ (K + 1)) (walk (fxArith S t) n tg z).leftIn =
        wnorm n (walk (fxArith S t) n tg z).leftIn := by rw [hm]
    refine hρL.trans (add_le_add (mul_le_mul_of_nonneg_left (by rw [ew]; exact vT) hslopes.2.2) ?_)
    rw [heL, emap_eval, ← cL]; exact pad_eval_ge _ _ _ hL1 hL2 _
  -- left input difference (eq. `eq:on-top`): the gain chain of `Math/StoredTreeGain.lean`
  set R := (walk (fxArith S t) n tg z).right.ret with hR
  set Rs := (walk (storedArith S t) n tg z).right.ret with hRs
  set Δ : WalkPoly ℝ := fun i => toR R i - Rs i with hΔ
  set BM := walkTree (storedArith S t) n false tg.a0 (fun s => z (n + s)) K 0 0
    (fun i => (walk (storedArith S t) n tg z).leftIn i +
      idealRoot (Math.Walk.idealTreeOf f g F G) n Δ i) with hBM
  have slotL : ∀ (tin : WalkPoly ℝ) (j : ℕ), j < n →
      ((walkTree (storedArith S t) n false tg.a0 (fun s => z (n + s)) K 0 0 tin).visits.getD j
        ⟨0, 0, 0⟩).slot = 2 ^ K - 1 - j / 2 := by
    intro tin j hj
    rw [walkTree_slot _ _ _ _ _ _ _ _ _ (by omega)]; simp
  have lenL : ∀ (tin : WalkPoly ℝ),
      (walkTree (storedArith S t) n false tg.a0 (fun s => z (n + s)) K 0 0 tin).visits.length = n := by
    intro tin; rw [Math.Walk.walkTree_len, hm]
  have g1 := Math.StoredTreeGain.stored_gain hS P hG tg.a0 false K 0 0 hlog2 (by norm_num)
    (fun s => z (n + s)) (toR (walk (fxArith S t) n tg z).leftIn)
    (fun i => (walk (storedArith S t) n tg z).leftIn i +
      idealRoot (Math.Walk.idealTreeOf f g F G) n Δ i)
  have g2 := Math.StoredTreeGain.left_gain_idealRoot hS P hG tg.a0 (fun s => z (n + s))
    (walk (storedArith S t) n tg z).leftIn Δ
  rw [hLL, ← hBL] at g2
  have tri2 := centerDiff_triangle t BL' BM (walk (storedArith S t) n tg z).left n (lenL _) (lenL _)
    (walk_left_len _ hm tg z) (fun j hj => by rw [slotL _ j hj, slotL _ j hj])
  have tri := left_triangle t (walk (fxArith S t) n tg z).left (walk (storedArith S t) n tg z).left BL' n
    (walk_left_len _ hm tg z) (walk_left_len _ hm tg z) (lenL _)
    (fun j hj => by
      rw [slotL _ j hj, hAL, walkTree_slot _ _ _ _ _ _ _ _ _ (by omega)]; simp)
  -- the input difference of `g1`
  have hdiff : (fun i => toR (walk (fxArith S t) n tg z).leftIn i -
      ((walk (storedArith S t) n tg z).leftIn i + idealRoot (Math.Walk.idealTreeOf f g F G) n Δ i)) =
      fun i => (toR (fxRootMul t R) i - storedRoot t (toR R) i) +
        (storedRoot t Δ i - idealRoot (Math.Walk.idealTreeOf f g F G) n Δ i) := by
    funext i
    rw [hla, hlb]
    simp only [hΔ, storedRoot, slotMul, cmul]
    split_ifs <;> ring
  have hin : Math.StoredTreeGain.wnormR (2 ^ (K + 1)) (fun i => toR (walk (fxArith S t) n tg z).leftIn i -
      ((walk (storedArith S t) n tg z).leftIn i + idealRoot (Math.Walk.idealTreeOf f g F G) n Δ i)) ≤
      2 * Cert.Online.uR + Math.StoredTreeGain.d0 P * wdist n R Rs := by
    rw [hdiff, hm]
    refine (wnormR_add n _ _).trans (add_le_add ?_ ?_)
    · exact fxRootMul_error hS R
    · exact Math.StoredTreeGain.storedRoot_sub_le hS P hG Δ
  have hgnK : gn = P.gain (2 ^ (K + 1)) := by rw [hgn, hK]
  have hD : Math.StoredTreeGain.centerDiff t BL' (walk (storedArith S t) n tg z).left ≤
      2 * Cert.Online.uR * gn + (chi2 + d0 * gn) * eV.eval (gcoords S t n tg z) := by
    have hV0 : 0 ≤ wdist n R Rs := WalkError.wnormR_nonneg _ _
    have hΔV : Math.StoredTreeGain.wnormR n Δ = wdist n R Rs := rfl
    rw [hΔV] at g2
    have hg1 : Math.StoredTreeGain.centerDiff t BL' BM ≤ gn * (2 * Cert.Online.uR + d0 * wdist n R Rs) := by
      rw [hgnK]
      exact g1.trans (mul_le_mul_of_nonneg_left hin (hgain _))
    have hd0' : Math.StoredTreeGain.d0 P = d0 := rfl
    have hc2' : Math.StoredTreeGain.chi2 P = chi2 := rfl
    rw [hc2'] at g2
    have hVe : wdist n R Rs ≤ eV.eval (gcoords S t n tg z) := vV
    refine (tri2.trans (add_le_add hg1 g2)).trans ?_
    have e2 : gn * (2 * Cert.Online.uR + d0 * wdist n R Rs) + chi2 * wdist n R Rs =
        2 * Cert.Online.uR * gn + (chi2 + d0 * gn) * wdist n R Rs := by ring
    rw [e2]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hVe (add_nonneg hchi0 (mul_nonneg hd00 hgn0)))
  -- final assembly
  have hx0 : |gcoords S t n tg z 0| = 1 := by simp [gcoords]
  have hρR0 : 0 ≤ subCenterErr t (walk (fxArith S t) n tg z).right (walk (storedArith S t) n tg z).right :=
    Real.sqrt_nonneg _
  have hρL0 : 0 ≤ subCenterErr t (walk (fxArith S t) n tg z).left (walk (storedArith S t) n tg z).left :=
    Real.sqrt_nonneg _
  set Y := st.center.slope * eT.eval (gcoords S t n tg z) + eL.eval (gcoords S t n tg z) +
    ((chi2 + d0 * gn) * eV.eval (gcoords S t n tg z) + 2 * Cert.Online.uR * gn * 1) with hY
  have hρLY : subCenterErr t (walk (fxArith S t) n tg z).left (walk (storedArith S t) n tg z).left ≤ Y := by
    rw [hY]; linarith [tri, vL, hD]
  have hρ : Real.sqrt (subCenterErr t (walk (fxArith S t) n tg z).right (walk (storedArith S t) n tg z).right ^ 2 +
      subCenterErr t (walk (fxArith S t) n tg z).left (walk (storedArith S t) n tg z).left ^ 2) ≤
      Real.sqrt (eR.eval (gcoords S t n tg z) ^ 2 + Y ^ 2) :=
    Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ hρR0 vR 2) (pow_le_pow_left₀ hρL0 hρLY 2))
  have hW := disp_split (2 * n) (fun i => ((Walk.cFx S t tg z).getD i 0 : ℝ) / 2 ^ 64)
    (fun i => (Walk.cStored S t tg z).getD i 0)
    (fun i => (Walk.cIdeal (Math.Walk.idealTreeOf f g F G) n tg z).getD i 0)
    (fun i => (z i : ℝ)) (Walk.storedSigma t) P.k hk0 (stored_ideal_close hS tg z)
  beta_reduce at hW
  rw [rho_split htn hm tg z, ← energy_eq] at hW
  have hEv : 0 ≤ eE.eval (gcoords S t n tg z) := Math.ErrorCircuit.eval_nonneg _ (Math.ErrorCircuit.energy_WF _) _
  have hev : e.eval (gcoords S t n tg z) = P.rp * P.rm * (P.k * eE.eval (gcoords S t n tg z) +
      (1 + P.k) * Real.sqrt (eR.eval (gcoords S t n tg z) ^ 2 + Y ^ 2)) := by
    simp only [he, hrndE, hleftE, hrootE, Expr.eval, hx0, hY]
  rw [hev]
  have hsq0 : 0 ≤ Real.sqrt (eR.eval (gcoords S t n tg z) ^ 2 + Y ^ 2) := Real.sqrt_nonneg _
  have hb : 0 ≤ P.k * eE.eval (gcoords S t n tg z) +
      (1 + P.k) * Real.sqrt (eR.eval (gcoords S t n tg z) ^ 2 + Y ^ 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hρ (by linarith : (0 : ℝ) ≤ 1 + P.k)]

end FalconQ64.Math.CenterErrorProof
