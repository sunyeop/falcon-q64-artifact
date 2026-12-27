/-
Earlier reserve calculation with an active factor. Appendix C.5 of
the full paper uses the excess recurrence in `Cert.FullReserve`.

The calculation uses 128 draws per block, seven 64-bit reserve words
and 20-bit prefixes.

Python mirrored: `checks/kernels/samplerzac.py::group_deltas(order, active_factor, 20, 128, 7)` with the active
factor `u` of the leaf certificate (`Cert.DirectMoment`).

Recurrence (Python's list update, `f = [E f0] + [(A-H) f_j + H f_{j-1}]`):
`F(0,k) = 1`, `F(t+1,0) = E F(t,0)`, `F(t+1,k) = A F(t,k) + H (F(t,k-1) - F(t,k))` for `k > 0`,
with `A = active`, `H = hit`, `E = exhausted` of `group_deltas`:
* `active    = exp((β-1) u/2^77)`, `u = 0.29` (`β = 1880`), `u = 0.13` (`β = 3072`) (`activeU`),
* `hit       = 36 · 2^-20 · ρ^(β-1)`, `ρ = ratio = 1 + 2^-36`,
* `exhausted = active + ((ρ + 5 mass)^β - ρ^β)/5`,
  `mass = Σ_{i=1}^{18} 2 min(2^-20, ρ vmax/√(2π) exp(-(vmin (i-1/2))²/2)/(1-2^-40))`,
  `vmin = 0.56`, `vmax = 0.79`.

Contents.
* Part A: the real recurrence `reserveF A H E t k`; for `0 ≤ H ≤ A ≤ E` it is nonnegative and
  antitone in `k` (`reserveF_props`, `reserveF_nonneg`, `reserveF_anti`).
* Part B: an upward-rounded fixed-point evaluation on `ℕ` (scale `2^-p`, every product rounded
  up by one ulp) dominates the real recurrence for any parameters below the dyadic inputs
  (`iter_sound`).
* Part C: the Python parameters as real numbers (`activeR`, `hitR`, `massR`, `exhaustedR`) and
  dyadic upper bounds for them, each reduced to one inequality between natural numbers checked by
  the kernel. `π > 3.141592` (Mathlib `Real.pi_gt_d6`) and `exp y ≥ 1 + y` are the only analytic
  inputs; `exp(-x) ≤ (K/(K+x))^K` with `K = 2^12` for the Gaussian terms of `mass`.
* Part D: the kernel-checked DP (`decide +kernel`) and the main statements
  `reserve_bound_512_of_le`, `reserve_bound_1024_of_le`: `F(128,7) < (1+δ)^(128(β-1))` with the
  per-degree rational `δ = deltaR β = deltaNum β/2^256` (the least numerator passing the DP check;
  `δ < 2^-78.769` for `β = 1880`, `δ < 2^-79.873` for `β = 3072`), for every `(A,H,E)` with
  `0 ≤ H ≤ A ≤ E` below the Python parameters.
  The right side is bounded below by Bernoulli's inequality `(1+δ)^m ≥ 1 + mδ`, so no large power
  is evaluated on the right; the left side needs the 1024 upward-rounded DP steps only.

Witness generator: `scripts/direct/gen_reserve.py`; it only produces the integers below.
-/
import FalconQ64.Cert.ExpPoly
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.List.GetD

set_option autoImplicit false

namespace FalconQ64.Cert.DirectReserve

/-! ## Part A. The real recurrence -/

/-- `samplerzac.py::group_deltas`, the list `f` after `t` updates: `reserveF A H E t k` is the
entry with `k` remaining suffixes (`A = active`, `H = hit`, `E = exhausted`). -/
noncomputable def reserveF (A H E : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | t + 1, 0 => E * reserveF A H E t 0
  | t + 1, k + 1 =>
      A * reserveF A H E t (k + 1) + H * (reserveF A H E t k - reserveF A H E t (k + 1))

section Recurrence
variable {A H E : ℝ}

@[simp] theorem reserveF_zero (k : ℕ) : reserveF A H E 0 k = 1 := by
  rw [reserveF]

theorem reserveF_succ_zero (t : ℕ) : reserveF A H E (t + 1) 0 = E * reserveF A H E t 0 := by
  rw [reserveF]

theorem reserveF_succ_succ (t k : ℕ) :
    reserveF A H E (t + 1) (k + 1) =
      A * reserveF A H E t (k + 1) + H * (reserveF A H E t k - reserveF A H E t (k + 1)) := by
  rw [reserveF]

/-- Nonnegativity and the monotonicity `F(t,k+1) ≤ F(t,k)` used by the moment argument
(a suffix in reserve never hurts), for `0 ≤ H ≤ A ≤ E`. -/
theorem reserveF_props (hH : 0 ≤ H) (hHA : H ≤ A) (hAE : A ≤ E) (t : ℕ) :
    ∀ k, 0 ≤ reserveF A H E t k ∧ reserveF A H E t (k + 1) ≤ reserveF A H E t k := by
  induction t with
  | zero => intro k; simp
  | succ t ih =>
    intro k
    have hE : 0 ≤ E := by linarith
    have hAH : 0 ≤ A - H := sub_nonneg.2 hHA
    cases k with
    | zero =>
      obtain ⟨h0, h10⟩ := ih 0
      obtain ⟨h1, -⟩ := ih 1
      rw [reserveF_succ_zero, reserveF_succ_succ]
      refine ⟨mul_nonneg hE h0, ?_⟩
      nlinarith [mul_le_mul_of_nonneg_left h10 hAH, mul_le_mul_of_nonneg_right hAE h0]
    | succ k =>
      obtain ⟨hk, hk1⟩ := ih k
      obtain ⟨hk1', hk2⟩ := ih (k + 1)
      rw [reserveF_succ_succ, reserveF_succ_succ]
      refine ⟨?_, ?_⟩
      · nlinarith [mul_nonneg hAH hk1', mul_nonneg hH hk]
      · nlinarith [mul_le_mul_of_nonneg_left hk2 hAH, mul_le_mul_of_nonneg_left hk1 hH]

theorem reserveF_nonneg (hH : 0 ≤ H) (hHA : H ≤ A) (hAE : A ≤ E) (t k : ℕ) :
    0 ≤ reserveF A H E t k := (reserveF_props hH hHA hAE t k).1

theorem reserveF_anti (hH : 0 ≤ H) (hHA : H ≤ A) (hAE : A ≤ E) (t k : ℕ) :
    reserveF A H E t (k + 1) ≤ reserveF A H E t k := (reserveF_props hH hHA hAE t k).2

end Recurrence

/-! ## Part B. Upward-rounded fixed-point evaluation -/

/-- Multiply-then-round-up at scale `2^-p`: `x/2^p` rounded to the next multiple strictly above
its floor (one ulp of slack, never below `x/2^p`). -/
def cdiv (p x : ℕ) : ℕ := x / 2 ^ p + 1

/-- The entries `k ≥ 1` of one update: `⌈((a-h) y_k + h y_{k-1})/2^p⌉`. -/
def stepGo (p a h : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | prev, y :: ys => cdiv p ((a - h) * y + h * prev) :: stepGo p a h y ys

/-- One upward update of the whole list (entry `0`: `⌈e y_0/2^p⌉`). -/
def step (p a h e : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => cdiv p (e * x) :: stepGo p a h x xs

/-- `t` updates. -/
def iter (p a h e : ℕ) : ℕ → List ℕ → List ℕ
  | 0, v => v
  | t + 1, v => step p a h e (iter p a h e t v)

theorem stepGo_length (p a h : ℕ) : ∀ (prev : ℕ) (ys : List ℕ),
    (stepGo p a h prev ys).length = ys.length
  | _, [] => rfl
  | _, _ :: ys => by simp [stepGo, stepGo_length p a h _ ys]

theorem step_length (p a h e : ℕ) (v : List ℕ) : (step p a h e v).length = v.length := by
  cases v with
  | nil => rfl
  | cons x xs => simp [step, stepGo_length]

theorem iter_length (p a h e : ℕ) (v : List ℕ) : ∀ t, (iter p a h e t v).length = v.length
  | 0 => rfl
  | t + 1 => by rw [iter, step_length, iter_length p a h e v t]

theorem stepGo_getD (p a h : ℕ) : ∀ (prev : ℕ) (ys : List ℕ) (j : ℕ), j < ys.length →
    (stepGo p a h prev ys).getD j 0 = cdiv p ((a - h) * ys.getD j 0 + h * (prev :: ys).getD j 0)
  | _, [], _, hj => absurd hj (Nat.not_lt_zero _)
  | prev, y :: ys, 0, _ => by simp [stepGo]
  | prev, y :: ys, j + 1, hj => by
      simp only [stepGo, List.getD_cons_succ]
      exact stepGo_getD p a h y ys j (by simpa using hj)

theorem step_getD_zero (p a h e : ℕ) (v : List ℕ) (hv : 0 < v.length) :
    (step p a h e v).getD 0 0 = cdiv p (e * v.getD 0 0) := by
  cases v with
  | nil => simp at hv
  | cons x xs => simp [step]

theorem step_getD_succ (p a h e : ℕ) (v : List ℕ) (k : ℕ) (hk : k + 1 < v.length) :
    (step p a h e v).getD (k + 1) 0 = cdiv p ((a - h) * v.getD (k + 1) 0 + h * v.getD k 0) := by
  cases v with
  | nil => simp at hk
  | cons x xs =>
    simp only [step, List.getD_cons_succ]
    exact stepGo_getD p a h x xs k (by simpa using hk)

/-- `x/2^p/2^p ≤ ⌈x/2^p⌉/2^p` for the upward rounding. -/
theorem cdiv_ge (p x : ℕ) : (x : ℝ) / 2 ^ p / 2 ^ p ≤ (cdiv p x : ℝ) / 2 ^ p := by
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  rw [div_le_div_iff_of_pos_right hp, div_le_iff₀ hp]
  have h1 : x < (x / 2 ^ p + 1) * 2 ^ p := by
    have := Nat.div_add_mod x (2 ^ p)
    have := Nat.mod_lt x (show 0 < 2 ^ p by positivity)
    nlinarith
  unfold cdiv
  exact_mod_cast h1.le

/-- **Soundness of the upward evaluation.** For real parameters `0 ≤ H ≤ A ≤ E` below the dyadic
inputs `a/2^p, h/2^p, e/2^p` (`h ≤ a`), every entry of the evaluated list bounds the exact
recurrence from above. -/
theorem iter_sound {p a h e : ℕ} {A H E : ℝ} (hH : 0 ≤ H) (hHA : H ≤ A) (hAE : A ≤ E)
    (ha : A ≤ (a : ℝ) / 2 ^ p) (hh : H ≤ (h : ℝ) / 2 ^ p) (he : E ≤ (e : ℝ) / 2 ^ p)
    (hha : h ≤ a) (n : ℕ) (t : ℕ) :
    ∀ k, k < n → reserveF A H E t k ≤
      ((iter p a h e t (List.replicate n (2 ^ p))).getD k 0 : ℝ) / 2 ^ p := by
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  induction t with
  | zero =>
    intro k hk
    simp only [reserveF_zero, iter]
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_replicate]
    push_cast
    rw [div_self hp.ne']
  | succ t ih =>
    intro k hk
    set v := iter p a h e t (List.replicate n (2 ^ p)) with hv
    have hlen : v.length = n := by rw [hv, iter_length]; simp
    have hE0 : 0 ≤ E := by linarith
    cases k with
    | zero =>
      rw [reserveF_succ_zero]
      show E * reserveF A H E t 0 ≤ ((step p a h e v).getD 0 0 : ℝ) / 2 ^ p
      rw [step_getD_zero p a h e v (by omega)]
      refine le_trans ?_ (cdiv_ge p _)
      have h0 := reserveF_nonneg hH hHA hAE t 0
      have i0 := ih 0 hk
      calc E * reserveF A H E t 0 ≤ ((e : ℝ) / 2 ^ p) * ((v.getD 0 0 : ℝ) / 2 ^ p) :=
            mul_le_mul he i0 h0 (by positivity)
        _ = ((e * v.getD 0 0 : ℕ) : ℝ) / 2 ^ p / 2 ^ p := by push_cast; ring
    | succ k =>
      rw [reserveF_succ_succ]
      show _ ≤ ((step p a h e v).getD (k + 1) 0 : ℝ) / 2 ^ p
      rw [step_getD_succ p a h e v k (by omega)]
      refine le_trans ?_ (cdiv_ge p _)
      have h1 := reserveF_nonneg hH hHA hAE t (k + 1)
      have hd := sub_nonneg.2 (reserveF_anti hH hHA hAE t k)
      have i0 := ih k (by omega)
      have i1 := ih (k + 1) hk
      have hcast : (((a - h : ℕ) : ℝ)) = (a : ℝ) - h := Nat.cast_sub hha
      have hah : (0 : ℝ) ≤ ((a : ℝ) - h) / 2 ^ p := by
        rw [← hcast]; positivity
      have hh0 : (0 : ℝ) ≤ (h : ℝ) / 2 ^ p := by positivity
      calc A * reserveF A H E t (k + 1) + H * (reserveF A H E t k - reserveF A H E t (k + 1))
          ≤ (a : ℝ) / 2 ^ p * reserveF A H E t (k + 1) +
              (h : ℝ) / 2 ^ p * (reserveF A H E t k - reserveF A H E t (k + 1)) := by
            nlinarith [mul_le_mul_of_nonneg_right ha h1, mul_le_mul_of_nonneg_right hh hd]
        _ = ((a : ℝ) - h) / 2 ^ p * reserveF A H E t (k + 1) +
              (h : ℝ) / 2 ^ p * reserveF A H E t k := by ring
        _ ≤ ((a : ℝ) - h) / 2 ^ p * ((v.getD (k + 1) 0 : ℝ) / 2 ^ p) +
              (h : ℝ) / 2 ^ p * ((v.getD k 0 : ℝ) / 2 ^ p) := by
            nlinarith [mul_le_mul_of_nonneg_left i1 hah, mul_le_mul_of_nonneg_left i0 hh0]
        _ = (((a - h) * v.getD (k + 1) 0 + h * v.getD k 0 : ℕ) : ℝ) / 2 ^ p / 2 ^ p := by
            push_cast [hcast]; ring

/-! ## Part C. The Python parameters and their dyadic upper bounds -/

/-- `vmin`, `vmax`, `ratio`, `unit = 2^-prefix_bits` of `group_deltas`. -/
noncomputable def vminR : ℝ := 56 / 100
noncomputable def vmaxR : ℝ := 79 / 100
noncomputable def ratioR : ℝ := 1 + 1 / 2 ^ 36
noncomputable def unitR : ℝ := 1 / 2 ^ 20
/-- `norm = sqrt(2π)`. -/
noncomputable def normR : ℝ := Real.sqrt (2 * Real.pi)

/-- One summand of `mass` (Python `2*unit.min(ratio*vmax/norm*(-(vmin*(i-1/2))**2/2).exp()/(1-2^-40))`). -/
noncomputable def massTerm (i : ℕ) : ℝ :=
  2 * min unitR (ratioR * vmaxR / normR * Real.exp (-((vminR * ((i : ℝ) - 1 / 2)) ^ 2) / 2) /
    (1 - 1 / 2 ^ 40))

/-- `mass = sum(... for i in range(1,19))`. -/
noncomputable def massR : ℝ := ∑ i ∈ Finset.range 18, massTerm (i + 1)

/-- The active factor in percent: the leaf certificate (`Cert.DirectMoment`) proves the one-step bound
`exp(D_β) - 1 < u·2^-77` with `u = activePct β / 100`: `29` for `β = 1880` (Falcon-512), `13` for
`β = 3072` (Falcon-1024) (`samplerzac.py::PARAMETERS`); `100` otherwise. -/
def activePct (β : ℕ) : ℕ := if β = 1880 then 29 else if β = 3072 then 13 else 100

/-- `u = activePct β / 100`. -/
noncomputable def activeU (β : ℕ) : ℝ := (activePct β : ℝ) / 100

theorem activeU_pos (β : ℕ) : 0 < activeU β := by
  unfold activeU activePct; split_ifs <;> norm_num

theorem activeU_le_one (β : ℕ) : activeU β ≤ 1 := by
  unfold activeU activePct; split_ifs <;> norm_num

/-- `active = exp((order-1) u/2^77)`. -/
noncomputable def activeR (β : ℕ) : ℝ := Real.exp (((β : ℝ) - 1) * activeU β / 2 ^ 77)

/-- `hit = 36*unit*ratio**(order-1)`. -/
noncomputable def hitR (β : ℕ) : ℝ := 36 * unitR * ratioR ^ (β - 1)

/-- `exhausted = active + ((ratio+5*mass)**order - ratio**order)/5`. -/
noncomputable def exhaustedR (β : ℕ) : ℝ :=
  activeR β + ((ratioR + 5 * massR) ^ β - ratioR ^ β) / 5

/-- `exp(u/D) ≤ 1/(1 - u/D) ≤ a/2^p` from `2^p D ≤ a (D - u)`. -/
theorem exp_le_of_nat_div (u D a p : ℕ) (hu : u < D) (h : 2 ^ p * D ≤ a * (D - u)) :
    Real.exp ((u : ℝ) / D) ≤ (a : ℝ) / 2 ^ p := by
  set x : ℝ := (u : ℝ) / D with hx
  have hD : (0 : ℝ) < D := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le u) hu)
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  have hu' : (u : ℝ) < D := by exact_mod_cast hu
  have hx1 : x < 1 := by rw [hx, div_lt_one hD]; exact hu'
  have h1x : 0 < 1 - x := by linarith
  have hle : Real.exp x * (1 - x) ≤ 1 := by
    have := Real.add_one_le_exp (-x)
    calc Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos x).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hcast : ((D - u : ℕ) : ℝ) = (D : ℝ) - u := by
    rw [Nat.cast_sub hu.le]
  have hN : (2 : ℝ) ^ p * D ≤ a * ((D : ℝ) - u) := by
    rw [← hcast]; exact_mod_cast h
  have h1x' : 1 - x = ((D : ℝ) - u) / D := by rw [hx]; field_simp
  calc Real.exp x ≤ 1 / (1 - x) := by rw [le_div_iff₀ h1x]; exact hle
    _ = D / ((D : ℝ) - u) := by rw [h1x']; field_simp
    _ ≤ (a : ℝ) / 2 ^ p := by
        rw [div_le_div_iff₀ (by linarith) hp]; linarith

/-- `active ≤ a/2^256` from `2^256 (100·2^77) ≤ a (100·2^77 - (β-1) activePct β)`. -/
theorem activeR_le (β a : ℕ) (hβ : 1 ≤ β) (hu : (β - 1) * activePct β < 100 * 2 ^ 77)
    (h : 2 ^ 256 * (100 * 2 ^ 77) ≤ a * (100 * 2 ^ 77 - (β - 1) * activePct β)) :
    activeR β ≤ (a : ℝ) / 2 ^ 256 := by
  have e : ((β : ℝ) - 1) * activeU β / 2 ^ 77 =
      (((β - 1) * activePct β : ℕ) : ℝ) / ((100 * 2 ^ 77 : ℕ) : ℝ) := by
    unfold activeU
    rw [Nat.cast_mul, Nat.cast_sub hβ]
    push_cast
    ring
  unfold activeR
  rw [e]
  exact exp_le_of_nat_div _ _ a 256 hu h

theorem one_le_activeR (β : ℕ) (hβ : 1 ≤ β) : 1 ≤ activeR β := by
  unfold activeR
  apply Real.one_le_exp
  have : (1 : ℝ) ≤ β := by exact_mod_cast hβ
  have := activeU_pos β
  have : (0 : ℝ) ≤ (β : ℝ) - 1 := by linarith
  positivity

theorem hitR_le (β h : ℕ) (hc : 36 * (2 ^ 36 + 1) ^ (β - 1) * 2 ^ 256 ≤ h * (2 ^ 20 * 2 ^ (36 * (β - 1)))) :
    hitR β ≤ (h : ℝ) / 2 ^ 256 := by
  have hc1 : (36 : ℝ) * ((2 : ℝ) ^ 36 + 1) ^ (β - 1) * 2 ^ 256 ≤
      (h : ℝ) * (2 ^ 20 * 2 ^ (36 * (β - 1))) := by exact_mod_cast hc
  unfold hitR
  generalize β - 1 = n at hc1 ⊢
  generalize hR : (2 : ℝ) ^ 36 + 1 = R at hc1
  have hc2 : 36 * R ^ n * 2 ^ 256 ≤ h * (2 ^ 20 * ((2 : ℝ) ^ 36) ^ n) := by
    rw [← pow_mul]; exact hc1
  have hratio : ratioR = R / 2 ^ 36 := by unfold ratioR; rw [← hR]; field_simp
  unfold unitR
  rw [hratio, div_pow]
  rw [show (36 : ℝ) * (1 / 2 ^ 20) * (R ^ n / ((2 : ℝ) ^ 36) ^ n) =
      (36 * R ^ n) / (2 ^ 20 * ((2 : ℝ) ^ 36) ^ n) by field_simp]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem hitR_nonneg (β : ℕ) : 0 ≤ hitR β := by
  unfold hitR unitR ratioR; positivity

/-- `1/sqrt(2π) ≤ S/2^64` from `S² · 2 · 3.141592 ≥ 2^128` (Mathlib `Real.pi_gt_d6`). -/
theorem inv_normR_le (S : ℕ) (hS : 2 ^ 128 * 10 ^ 6 ≤ S ^ 2 * (2 * 3141592)) :
    1 / normR ≤ (S : ℝ) / 2 ^ 64 := by
  have hpi := Real.pi_gt_d6
  have hn : 0 < normR := Real.sqrt_pos.2 (by positivity)
  rw [div_le_iff₀ hn]
  set s : ℝ := (S : ℝ) / 2 ^ 64 with hs
  have hs0 : 0 ≤ s := by positivity
  have hS' : (2 : ℝ) ^ 128 * 10 ^ 6 ≤ (S : ℝ) ^ 2 * (2 * 3141592) := by exact_mod_cast hS
  have h1 : 1 ≤ s ^ 2 * (2 * Real.pi) := by
    have e : s ^ 2 * (2 * 3.141592) = (S : ℝ) ^ 2 * (2 * 3141592) / (2 ^ 128 * 10 ^ 6) := by
      rw [hs]; norm_num; ring
    have h2 : (1 : ℝ) ≤ s ^ 2 * (2 * 3.141592) := by
      rw [e, le_div_iff₀ (by positivity)]; linarith
    nlinarith [sq_nonneg s]
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (s ^ 2 * (2 * Real.pi)) := Real.sqrt_le_sqrt h1
    _ = s * normR := by
        rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs0]; rfl

/-- `exp(-x) ≤ (K/(K+x))^K` for `x ≥ 0` (from `exp(x/K) ≥ 1 + x/K`). -/
theorem exp_neg_le_pow (x : ℝ) (hx : 0 ≤ x) (K : ℕ) (hK : 0 < K) :
    Real.exp (-x) ≤ ((K : ℝ) / (K + x)) ^ K := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have e : Real.exp (-x) = Real.exp (-x / K) ^ K := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp
  rw [e]
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  have h1 : 1 + x / K ≤ Real.exp (x / K) := by linarith [Real.add_one_le_exp (x / K)]
  have h2 : Real.exp (-x / K) = (Real.exp (x / K))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [h2, show (K : ℝ) / (K + x) = (1 + x / K)⁻¹ by field_simp]
  exact inv_anti₀ (by positivity) h1

/-- Exponent of the `mass` summand: `(vmin (i-1/2))²/2 = 49 (2i-1)²/1250`. -/
theorem massArg (i : ℕ) (hi : 1 ≤ i) :
    (vminR * ((i : ℝ) - 1 / 2)) ^ 2 / 2 = ((49 * (2 * i - 1) ^ 2 : ℕ) : ℝ) / 1250 := by
  have : ((2 * i - 1 : ℕ) : ℝ) = 2 * (i : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  push_cast [this]
  unfold vminR; ring

/-- `c_N/c_D = ρ vmax (S/2^64)/(1-2^-40)` with `S/2^64 ≥ 1/sqrt(2π)`. -/
def cNum (S : ℕ) : ℕ := (2 ^ 36 + 1) * 79 * S * 2 ^ 40
def cDen : ℕ := 2 ^ 36 * 100 * 2 ^ 64 * (2 ^ 40 - 1)

/-- Integer check of one Gaussian summand bound `gq/2^64 ≥ 2 c (1250K/(1250K+q))^K`,
`q = 49(2i-1)²` (used with `K = 4096`). -/
def massTermCheck (S i g K : ℕ) : Bool :=
  decide (2 ^ 64 * 2 * cNum S * (1250 * K) ^ K ≤ g * (cDen * (1250 * K + 49 * (2 * i - 1) ^ 2) ^ K))

theorem massTerm_le_unit (i : ℕ) : massTerm i ≤ 2 / 2 ^ 20 := by
  unfold massTerm unitR
  have := min_le_left (1 / 2 ^ 20 : ℝ) (ratioR * vmaxR / normR *
    Real.exp (-((vminR * ((i : ℝ) - 1 / 2)) ^ 2) / 2) / (1 - 1 / 2 ^ 40))
  linarith

theorem massTerm_nonneg (i : ℕ) : 0 ≤ massTerm i := by
  unfold massTerm
  have h40 : (0 : ℝ) < 1 - 1 / 2 ^ 40 := by norm_num
  have hn : 0 ≤ normR := Real.sqrt_nonneg _
  have h1 : 0 ≤ ratioR * vmaxR / normR * Real.exp (-((vminR * ((i : ℝ) - 1 / 2)) ^ 2) / 2) := by
    unfold ratioR vmaxR; positivity
  have h2 := div_nonneg h1 h40.le
  have hu : 0 ≤ unitR := by unfold unitR; positivity
  exact mul_nonneg (by norm_num) (le_min hu h2)

theorem massTerm_le_gauss (S i g K : ℕ) (hi : 1 ≤ i) (hK : 0 < K)
    (hS : 2 ^ 128 * 10 ^ 6 ≤ S ^ 2 * (2 * 3141592)) (hc : massTermCheck S i g K = true) :
    massTerm i ≤ (g : ℝ) / 2 ^ 64 := by
  unfold massTermCheck at hc
  have hc' := of_decide_eq_true hc
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 49 * (2 * i - 1) ^ 2 := ⟨_, rfl⟩
  rw [← hq] at hc'
  have h40 : (0 : ℝ) < 1 - 1 / 2 ^ 40 := by norm_num
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  -- the Gaussian factor
  have hexp : Real.exp (-((vminR * ((i : ℝ) - 1 / 2)) ^ 2) / 2) ≤
      ((1250 : ℝ) * K) ^ K / ((1250 : ℝ) * K + q) ^ K := by
    rw [neg_div, massArg i hi, ← hq]
    refine (exp_neg_le_pow _ (by positivity) K hK).trans (le_of_eq ?_)
    rw [← div_pow]; congr 1; field_simp
  have hinv := inv_normR_le S hS
  unfold massTerm
  refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) ?_
  rw [div_eq_mul_one_div (ratioR * vmaxR) normR]
  generalize hX : ((1250 : ℝ) * K) ^ K = X at hexp
  generalize hY : ((1250 : ℝ) * K + q) ^ K = Y at hexp
  have hX0 : 0 ≤ X := by rw [← hX]; positivity
  have hY0 : 0 < Y := by rw [← hY]; positivity
  have hr : 0 ≤ ratioR * vmaxR := by unfold ratioR vmaxR; positivity
  have hs0 : (0 : ℝ) ≤ (S : ℝ) / 2 ^ 64 := by positivity
  have hstep : ratioR * vmaxR * (1 / normR) * Real.exp (-((vminR * ((i : ℝ) - 1 / 2)) ^ 2) / 2) ≤
      ratioR * vmaxR * ((S : ℝ) / 2 ^ 64) * (X / Y) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hinv hr) hexp (Real.exp_pos _).le
      (mul_nonneg hr hs0)
  have hstep2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hstep h40.le)
    (show (0 : ℝ) ≤ 2 by norm_num)
  refine hstep2.trans ?_
  have hD : (0 : ℝ) < cDen := by unfold cDen; norm_num
  have hceq : ratioR * vmaxR * ((S : ℝ) / 2 ^ 64) / (1 - 1 / 2 ^ 40) = (cNum S : ℝ) / cDen := by
    unfold ratioR vmaxR cNum cDen
    push_cast
    field_simp
    ring
  have hc3 : (2 : ℝ) ^ 64 * 2 * cNum S * ((1250 : ℝ) * K) ^ K ≤
      g * (cDen * ((1250 : ℝ) * K + q) ^ K) := by exact_mod_cast hc'
  rw [hX, hY] at hc3
  calc 2 * (ratioR * vmaxR * ((S : ℝ) / 2 ^ 64) * (X / Y) / (1 - 1 / 2 ^ 40))
      = 2 * (ratioR * vmaxR * ((S : ℝ) / 2 ^ 64) / (1 - 1 / 2 ^ 40)) * (X / Y) := by ring
    _ = (2 * cNum S * X : ℝ) / (cDen * Y) := by rw [hceq]; field_simp
    _ ≤ (g : ℝ) / 2 ^ 64 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith

/-! ### Concrete witnesses (from `gen_reserve.py`) -/

/-- `S/2^64 ≥ 1/sqrt(2·3.141592)`. -/
def sNum : ℕ := 7359186912265024342

theorem sNum_ok : 2 ^ 128 * 10 ^ 6 ≤ sNum ^ 2 * (2 * 3141592) := by decide +kernel

/-- Gaussian bounds `gq_i/2^64` for `i = 10, …, 18` (index `i - 10`). -/
def gq : List ℕ :=
  [8517084335891, 374584794572, 12087304530, 286396508, 4986932, 63875, 603, 5, 1]

/-- `mass ≤ massNum/2^64`: `9 · 2·2^-20 + Σ_{i=10}^{18} gq_i/2^64`. -/
def massNum : ℕ := 18 * 2 ^ 44 + gq.sum

theorem massNum_eq : massNum = 325563396682405 := by decide +kernel

theorem gq_checks :
    (List.range 9).all (fun j => massTermCheck sNum (j + 10) (gq.getD j 0) 4096) = true := by
  decide +kernel

theorem massR_le : massR ≤ (massNum : ℝ) / 2 ^ 64 := by
  have hc : ∀ j, j < 9 → massTermCheck sNum (j + 10) (gq.getD j 0) 4096 = true := by
    intro j hj
    have := gq_checks
    rw [List.all_eq_true] at this
    exact this j (List.mem_range.2 hj)
  have g : ∀ j, j < 9 → massTerm (j + 10) ≤ ((gq.getD j 0 : ℕ) : ℝ) / 2 ^ 64 := fun j hj =>
    massTerm_le_gauss sNum (j + 10) _ 4096 (by omega) (by norm_num) sNum_ok (hc j hj)
  have u := massTerm_le_unit
  unfold massR
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have g0 := g 0 (by norm_num); have g1 := g 1 (by norm_num); have g2 := g 2 (by norm_num)
  have g3 := g 3 (by norm_num); have g4 := g 4 (by norm_num); have g5 := g 5 (by norm_num)
  have g6 := g 6 (by norm_num); have g7 := g 7 (by norm_num); have g8 := g 8 (by norm_num)
  simp only [gq, List.getD_cons_zero, List.getD_cons_succ] at g0 g1 g2 g3 g4 g5 g6 g7 g8
  norm_num at g0 g1 g2 g3 g4 g5 g6 g7 g8 ⊢
  rw [massNum_eq]
  have u1 := u 1; have u2 := u 2; have u3 := u 3; have u4 := u 4; have u5 := u 5
  have u6 := u 6; have u7 := u 7; have u8 := u 8; have u9 := u 9
  norm_num at u1 u2 u3 u4 u5 u6 u7 u8 u9 ⊢
  linarith

theorem massR_nonneg : 0 ≤ massR := Finset.sum_nonneg (fun i _ => massTerm_nonneg (i + 1))

/-- `exhausted ≤ (a + de)/2^256` from `active ≤ a/2^256`, `mass ≤ M/2^64` and
`(r+5M)^β 2^256 ≤ 5 de 2^(64β) + r^β 2^256`, `r = 2^64 + 2^28` (`ratio = r/2^64`). -/
theorem exhaustedR_le (β a de : ℕ) (ha : activeR β ≤ (a : ℝ) / 2 ^ 256)
    (hc : (2 ^ 64 + 2 ^ 28 + 5 * massNum) ^ β * 2 ^ 256 ≤
      5 * de * 2 ^ (64 * β) + (2 ^ 64 + 2 ^ 28) ^ β * 2 ^ 256) :
    exhaustedR β ≤ ((a + de : ℕ) : ℝ) / 2 ^ 256 := by
  have hc2 : ((2 : ℝ) ^ 64 + 2 ^ 28 + 5 * (massNum : ℝ)) ^ β * 2 ^ 256 ≤
      5 * (de : ℝ) * 2 ^ (64 * β) + ((2 : ℝ) ^ 64 + 2 ^ 28) ^ β * 2 ^ 256 := by exact_mod_cast hc
  have hm := massR_le
  have hm0 := massR_nonneg
  have hr : ratioR = ((2 : ℝ) ^ 64 + 2 ^ 28) / 2 ^ 64 := by unfold ratioR; norm_num
  rw [pow_mul] at hc2
  generalize hR : (2 : ℝ) ^ 64 + 2 ^ 28 = R at hc2 hr
  generalize hT : (2 : ℝ) ^ 64 = T at hc2 hr hm
  generalize hMm : (massNum : ℝ) = Mm at hc2 hm
  have hT0 : 0 < T := by rw [← hT]; positivity
  have hR0 : 0 ≤ R := by rw [← hR]; positivity
  have hpow : (ratioR + 5 * massR) ^ β ≤ ((R + 5 * Mm) / T) ^ β := by
    apply pow_le_pow_left₀ (by unfold ratioR; positivity)
    rw [hr, add_div, mul_div_assoc]
    linarith
  have key : ((R + 5 * Mm) / T) ^ β - (R / T) ^ β ≤ 5 * (de : ℝ) / 2 ^ 256 := by
    rw [div_pow, div_pow, ← sub_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  unfold exhaustedR
  rw [hr]
  rw [hr] at hpow
  have hsplit : (((a + de : ℕ) : ℝ)) / 2 ^ 256 = (a : ℝ) / 2 ^ 256 + (de : ℝ) / 2 ^ 256 := by
    push_cast; ring
  rw [hsplit]
  have : ((R / T + 5 * massR) ^ β - (R / T) ^ β) / 5 ≤ (de : ℝ) / 2 ^ 256 := by
    rw [div_le_iff₀ (by norm_num)]
    have : (de : ℝ) / 2 ^ 256 * 5 = 5 * (de : ℝ) / 2 ^ 256 := by ring
    rw [this]; linarith
  linarith

theorem activeR_le_exhaustedR (β : ℕ) : activeR β ≤ exhaustedR β := by
  unfold exhaustedR
  have : ratioR ^ β ≤ (ratioR + 5 * massR) ^ β :=
    pow_le_pow_left₀ (by unfold ratioR; positivity) (by linarith [massR_nonneg]) β
  linarith

/-! ## Part D. The checked recurrence -/

/-- Fixed-point scale of the DP and of `δ`. -/
def scaleP : ℕ := 256

/-- `F(128,7)` evaluated upward at scale `2^-256` from `F(0,·) = 1`. -/
def dpValue (a h e : ℕ) : ℕ := (iter scaleP a h e 128 (List.replicate 8 (2 ^ scaleP))).getD 7 0

/-- The numerator of `δ = deltaNum β / 2^256`: for `β = 1880` and `β = 3072` the least integer
passing the DP check `dpCheck` below (`gen_reserve.py`); `0` otherwise. -/
def deltaNum (β : ℕ) : ℕ :=
  if β = 1880 then 224730462348310192832359844281715362031447135677250788
  else if β = 3072 then 104573764385554803371083149865119810222413938735611676
  else 0

/-- The per-draw rational `δ = deltaNum β / 2^256` of the reserve certificate. -/
noncomputable def deltaR (β : ℕ) : ℝ := (deltaNum β : ℝ) / 2 ^ 256

theorem deltaR_nonneg (β : ℕ) : 0 ≤ deltaR β := by unfold deltaR; positivity

/-- `q < 2^{-k/1000}` from `q^1000 < 2^{-k}`. -/
theorem lt_two_rpow_milli_of_nat (a b k : ℕ) (hb : 0 < b) (h : a ^ 1000 * 2 ^ k < b ^ 1000) :
    (a : ℝ) / b < (2 : ℝ) ^ (-(k : ℝ) / 1000) := by
  have hq : (0 : ℝ) ≤ (a : ℝ) / b := by positivity
  rw [← pow_lt_pow_iff_left₀ hq (Real.rpow_nonneg (by norm_num) _) (by norm_num : (1000 : ℕ) ≠ 0),
    ← Real.rpow_natCast ((2 : ℝ) ^ (-(k : ℝ) / 1000)), ← Real.rpow_mul (by norm_num),
    show -(k : ℝ) / 1000 * ((1000 : ℕ) : ℝ) = -(k : ℝ) by push_cast; ring,
    Real.rpow_neg (by norm_num), Real.rpow_natCast, div_pow, inv_eq_one_div,
    div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

/-- `δ(1880) < 2^-78.769`. -/
theorem deltaR_1880_lt : deltaR 1880 < (2 : ℝ) ^ (-(78769 : ℝ) / 1000) := by
  have h := lt_two_rpow_milli_of_nat (deltaNum 1880) (2 ^ 256) 78769 (by positivity)
    (by decide +kernel)
  have e : ((2 ^ 256 : ℕ) : ℝ) = (2 : ℝ) ^ 256 := by norm_num
  rw [e] at h
  exact h

/-- `δ(3072) < 2^-79.873`. -/
theorem deltaR_3072_lt : deltaR 3072 < (2 : ℝ) ^ (-(79873 : ℝ) / 1000) := by
  have h := lt_two_rpow_milli_of_nat (deltaNum 3072) (2 ^ 256) 79873 (by positivity)
    (by decide +kernel)
  have e : ((2 ^ 256 : ℕ) : ℝ) = (2 : ℝ) ^ 256 := by norm_num
  rw [e] at h
  exact h

/-- The DP check: `F(128,7) < 1 + 128(β-1) δ` at scale `2^-256`. -/
def dpCheck (β a h e : ℕ) : Bool :=
  decide (dpValue a h e < 2 ^ scaleP + 128 * (β - 1) * deltaNum β)

/-- **From a passing DP check to the bound**, for all real `0 ≤ H ≤ A ≤ E` below the inputs. -/
theorem reserve_lt_of_check {β a h e : ℕ} {A H E : ℝ} (hH : 0 ≤ H) (hHA : H ≤ A) (hAE : A ≤ E)
    (ha : A ≤ (a : ℝ) / 2 ^ 256) (hh : H ≤ (h : ℝ) / 2 ^ 256) (he : E ≤ (e : ℝ) / 2 ^ 256)
    (hha : h ≤ a) (hc : dpCheck β a h e = true) :
    reserveF A H E 128 7 < (1 + deltaR β) ^ (128 * (β - 1)) := by
  have hs := iter_sound (p := scaleP) hH hHA hAE ha hh he hha 8 128 7 (by norm_num)
  have hc' := of_decide_eq_true hc
  have hc'' : ((dpValue a h e : ℕ) : ℝ) < ((2 ^ scaleP + 128 * (β - 1) * deltaNum β : ℕ) : ℝ) := by
    exact_mod_cast hc'
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ deltaR β by linarith [deltaR_nonneg β])
    (128 * (β - 1))
  refine lt_of_lt_of_le ?_ hb
  refine lt_of_le_of_lt hs ?_
  unfold dpValue at hc''
  unfold deltaR scaleP at *
  rw [div_lt_iff₀ (by positivity)]
  push_cast at hc'' ⊢
  rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ (by positivity)]
  linarith

/-! ### Concrete inputs (from `gen_reserve.py`) -/

def a512 : ℕ := 115792089237316195423988521081274523602175513703215909037322528722882928365873
def h512 : ℕ := 3975406004451083292717506034874295551203443281325329910262429847644052718
def e512 : ℕ := 119970914688744716549577972569936515625181602277420055941349353765794660086609
def a1024 : ℕ := 115792089237316195423876894106077852257731994283364600275106622203657921225078
def h1024 : ℕ := 3975406073408011131009561766277858864386453297512950585109967892840654790
def e1024 : ℕ := 123002975680941197411723337139537714472813848446249663623282851160546307154234

theorem a512_ok : 2 ^ 256 * (100 * 2 ^ 77) ≤ a512 * (100 * 2 ^ 77 - (1880 - 1) * activePct 1880) := by
  decide +kernel
theorem a1024_ok : 2 ^ 256 * (100 * 2 ^ 77) ≤ a1024 * (100 * 2 ^ 77 - (3072 - 1) * activePct 3072) := by
  decide +kernel
theorem h512_ok : 36 * (2 ^ 36 + 1) ^ (1880 - 1) * 2 ^ 256 ≤
    h512 * (2 ^ 20 * 2 ^ (36 * (1880 - 1))) := by decide +kernel
theorem h1024_ok : 36 * (2 ^ 36 + 1) ^ (3072 - 1) * 2 ^ 256 ≤
    h1024 * (2 ^ 20 * 2 ^ (36 * (3072 - 1))) := by decide +kernel
theorem e512_ok : (2 ^ 64 + 2 ^ 28 + 5 * massNum) ^ 1880 * 2 ^ 256 ≤
    5 * (e512 - a512) * 2 ^ (64 * 1880) + (2 ^ 64 + 2 ^ 28) ^ 1880 * 2 ^ 256 := by decide +kernel
theorem e1024_ok : (2 ^ 64 + 2 ^ 28 + 5 * massNum) ^ 3072 * 2 ^ 256 ≤
    5 * (e1024 - a1024) * 2 ^ (64 * 3072) + (2 ^ 64 + 2 ^ 28) ^ 3072 * 2 ^ 256 := by decide +kernel
theorem order512_ok : h512 ≤ a512 ∧ a512 ≤ e512 ∧ h512 < 2 ^ 256 := by decide +kernel
theorem order1024_ok : h1024 ≤ a1024 ∧ a1024 ≤ e1024 ∧ h1024 < 2 ^ 256 := by decide +kernel
theorem act512_ok : (1880 - 1) * activePct 1880 < 100 * 2 ^ 77 := by decide +kernel
theorem act1024_ok : (3072 - 1) * activePct 3072 < 100 * 2 ^ 77 := by decide +kernel

theorem dp512_ok : dpCheck 1880 a512 h512 e512 = true := by decide +kernel
theorem dp1024_ok : dpCheck 3072 a1024 h1024 e1024 = true := by decide +kernel

/-- The three Python parameters are below the dyadic inputs, and `0 ≤ hit ≤ active ≤ exhausted`. -/
theorem params_le (β a h e : ℕ) (hβ : 1 ≤ β) (hu : (β - 1) * activePct β < 100 * 2 ^ 77)
    (hA : 2 ^ 256 * (100 * 2 ^ 77) ≤ a * (100 * 2 ^ 77 - (β - 1) * activePct β))
    (hHc : 36 * (2 ^ 36 + 1) ^ (β - 1) * 2 ^ 256 ≤ h * (2 ^ 20 * 2 ^ (36 * (β - 1))))
    (hEc : (2 ^ 64 + 2 ^ 28 + 5 * massNum) ^ β * 2 ^ 256 ≤
      5 * (e - a) * 2 ^ (64 * β) + (2 ^ 64 + 2 ^ 28) ^ β * 2 ^ 256)
    (hae : a ≤ e) (h1 : h < 2 ^ 256) :
    activeR β ≤ (a : ℝ) / 2 ^ 256 ∧ hitR β ≤ (h : ℝ) / 2 ^ 256 ∧ exhaustedR β ≤ (e : ℝ) / 2 ^ 256 ∧
      0 ≤ hitR β ∧ hitR β ≤ activeR β ∧ activeR β ≤ exhaustedR β := by
  have hA' := activeR_le β a hβ hu hA
  have hH' := hitR_le β h hHc
  have hE' := exhaustedR_le β a (e - a) hA' hEc
  rw [Nat.add_sub_cancel' hae] at hE'
  refine ⟨hA', hH', hE', hitR_nonneg β, ?_, activeR_le_exhaustedR β⟩
  have : (h : ℝ) / 2 ^ 256 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast h1.le
  linarith [one_le_activeR β hβ]

/-- **Reserve bound, Falcon-512 (β = 1880).** For every `0 ≤ H ≤ A ≤ E` with `A ≤ active`,
`H ≤ hit`, `E ≤ exhausted` (Python `group_deltas(1880, 29, 20, 128, 7)`, i.e. `u = 0.29`):
`F(128,7) < (1+δ)^(128·1879)` with the rational `δ = deltaR 1880 < 2^-78.769`. -/
theorem reserve_bound_512_of_le {A H E : ℝ} (hH : 0 ≤ H) (hHA : H ≤ A) (hAE : A ≤ E)
    (hA : A ≤ activeR 1880) (hHh : H ≤ hitR 1880) (hE : E ≤ exhaustedR 1880) :
    reserveF A H E 128 7 < (1 + deltaR 1880) ^ (128 * (1880 - 1)) := by
  obtain ⟨o1, o2, o3⟩ := order512_ok
  obtain ⟨pA, pH, pE, -, -, -⟩ := params_le 1880 a512 h512 e512 (by norm_num) act512_ok
    a512_ok h512_ok e512_ok o2 o3
  exact reserve_lt_of_check hH hHA hAE (hA.trans pA) (hHh.trans pH) (hE.trans pE) o1 dp512_ok

/-- **Reserve bound, Falcon-1024 (β = 3072, `u = 0.13`)**, `δ = deltaR 3072 < 2^-79.873`. -/
theorem reserve_bound_1024_of_le {A H E : ℝ} (hH : 0 ≤ H) (hHA : H ≤ A) (hAE : A ≤ E)
    (hA : A ≤ activeR 3072) (hHh : H ≤ hitR 3072) (hE : E ≤ exhaustedR 3072) :
    reserveF A H E 128 7 < (1 + deltaR 3072) ^ (128 * (3072 - 1)) := by
  obtain ⟨o1, o2, o3⟩ := order1024_ok
  obtain ⟨pA, pH, pE, -, -, -⟩ := params_le 3072 a1024 h1024 e1024 (by norm_num) act1024_ok
    a1024_ok h1024_ok e1024_ok o2 o3
  exact reserve_lt_of_check hH hHA hAE (hA.trans pA) (hHh.trans pH) (hE.trans pE) o1 dp1024_ok

end FalconQ64.Cert.DirectReserve
