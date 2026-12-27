/-
Full paper, section "Sampling with a shared reserve".
The counter in runSteps continues to count requests after depletion.
The binomial moments below bound the probability of an eighth request
under an arbitrary adaptive pair policy on a uniform 376-byte block.
-/
import FalconQ64.Math.DirectBlockDist
import FalconQ64.Math.DirectCellMass

set_option autoImplicit false

namespace FalconQ64.Math.FullLeafRequests

open FalconQ64.Spec FalconQ64.Spec.DirectGroup FalconQ64.Spec.PathDist
open DirectBlockDist
open DirectCellMass (boundaryP boundary_prefix_card oneCore_snd_boundary dens_map_uniform)

noncomputable section

abbrev Prefix := Fin (2 ^ 20)

/-- The uniform law is unchanged by replacing one coordinate by a
fresh uniform value. The other coordinates need not be independent of
the function being averaged. -/
private theorem sum_refresh {α γ : Type} [Fintype α] [Fintype γ]
    (g : α → γ → α) (r : α → γ) (h1 : ∀ a c, g (g a c) (r a) = a)
    (h2 : ∀ a c, r (g a c) = c) (f : α → ℝ) :
    ∑ a, ∑ c, f (g a c) = (Fintype.card γ : ℝ) * ∑ a, f a := by
  let e : α × γ ≃ α × γ :=
    { toFun := fun p => (g p.1 p.2, r p.1)
      invFun := fun p => (g p.1 p.2, r p.1)
      left_inv := fun p => by simp [h1, h2]
      right_inv := fun p => by simp [h1, h2] }
  have eq := Fintype.sum_equiv e (fun p => f (g p.1 p.2)) (fun p => f p.1) (fun _ => rfl)
  simpa only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] using eq

def replace (j : Fin 128) (b : Block376) (x : Prefix) : Block376 :=
  (Equiv.ofBijective decodeBlock decode_bijective).symm
    (Function.update (decodeBlock b).1 j x, (decodeBlock b).2)

theorem decode_replace (j : Fin 128) (b : Block376) (x : Prefix) :
    decodeBlock (replace j b x) = (Function.update (decodeBlock b).1 j x, (decodeBlock b).2) :=
  (Equiv.ofBijective decodeBlock decode_bijective).apply_symm_apply _

theorem sum_replace (j : Fin 128) (f : Block376 → ℝ) :
    ∑ b, ∑ x, f (replace j b x) = 2 ^ 20 * ∑ b, f b := by
  have h := sum_refresh (replace j) (fun b => (decodeBlock b).1 j)
    (by intro b x; apply decode_injective; simp [decode_replace])
    (by intro b x; simp [decode_replace]) f
  simpa only [Prefix, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using h

theorem prefix_self (j : Fin 128) (b : Block376) (x : Prefix) :
    prefixOf (replace j b x) j = x := by
  rw [← pAt_decode _ _ j.isLt, decode_replace]
  exact pAt_update_self _ _ j.isLt _

theorem prefix_earlier (j : Fin 128) (b : Block376) (x : Prefix) (i : ℕ) (hi : i < j) :
    prefixOf (replace j b x) i = prefixOf b i := by
  have h := hi.trans j.isLt
  rw [← pAt_decode _ _ h, ← pAt_decode b _ h, decode_replace]
  exact pAt_update_ne _ _ j.isLt _ _ hi.ne

theorem reserve_replace (j : Fin 128) (b : Block376) (x : Prefix) (used : ℕ) :
    reserve (replace j b x) used = reserve b used := by
  rw [← sAt_decode, ← sAt_decode b, decode_replace]

/-- No previous output or request can depend on a later prefix. -/
theorem past (deg : Degree) (π : Policy) (j : Fin 128) (b : Block376) (x : Prefix)
    (t : ℕ) (ht : 2 * t ≤ j) :
    runSteps deg π (replace j b x) t = runSteps deg π b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hmod : t % 64 = t := Nat.mod_eq_of_lt (by omega)
    simp only [runSteps, ih (by omega), pair, hmod, one, reserve_replace,
      prefix_earlier j b x (2 * t) (by omega), prefix_earlier j b x (2 * t + 1) (by omega)]

def hit (deg : Degree) (a : ℕ × ℕ) (x : ℕ) : ℕ :=
  if boundaryP deg a.2 (scaledSquareOf a.1) (scaleOf a.1) x then 1 else 0

theorem hit_le (deg : Degree) (a : ℕ × ℕ) :
    (∑ x : Prefix, (hit deg a x : ℝ)) ≤ 36 := by
  suffices (∑ x : Prefix, hit deg a x) ≤ 36 by exact_mod_cast this
  rw [Fin.sum_univ_eq_sum_range (hit deg a)]
  unfold hit
  rw [Finset.sum_boole]
  exact boundary_prefix_card _ _ _ _

theorem one_count (deg : Degree) (w c x : ℕ) (b : Block376) (u : ℕ) :
    (one deg c x (scaledSquareOf w) (scaleOf w) b u).2 = u + hit deg (w,c) x := by
  simp only [one, oneCore_snd_boundary, decide_eq_true_eq, hit]

def p : ℝ := 36 / 2 ^ 20

/-- Resampling the current prefix preserves the history and any
nonnegative weight computed from it. This gives a conditional bound
without assuming the request indicators are independent. -/
theorem weighted_hit (deg : Degree) (j : Fin 128) (a : Block376 → ℕ × ℕ)
    (weight : Block376 → ℝ) (hw : ∀ b, 0 ≤ weight b)
    (ha : ∀ b x, a (replace j b x) = a b)
    (hp : ∀ b x, weight (replace j b x) = weight b) :
    (∑ b, weight b * (hit deg (a b) (prefixOf b j) : ℝ)) ≤ p * ∑ b, weight b := by
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 2 ^ 20)
  rw [← sum_replace j (fun b => weight b * (hit deg (a b) (prefixOf b j) : ℝ)),
    ← mul_assoc, show (2 : ℝ) ^ 20 * p = 36 by norm_num [p], Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  simp only [ha, hp, prefix_self, ← Finset.mul_sum]
  rw [mul_comm (36 : ℝ)]
  exact mul_le_mul_of_nonneg_left (hit_le deg _) (hw b)

def moment (f : Block376 → ℕ) (k : ℕ) : ℝ :=
  (∑ b, ((f b).choose k : ℝ)) / (Fintype.card Block376 : ℝ)

def Bound (t : ℕ) (f : Block376 → ℕ) : Prop :=
  ∀ k, moment f k ≤ (t.choose k : ℝ) * p ^ k

theorem moment_zero (f : Block376 → ℕ) : moment f 0 = 1 := by
  have hc : 0 < (Fintype.card Block376 : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [moment, Nat.choose_zero_right, Nat.cast_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, div_self hc.ne']

private theorem update_choose (deg : Degree) (a : ℕ × ℕ) (x n k : ℕ) :
    ((n + hit deg a x).choose (k + 1) : ℝ) =
      (n.choose (k + 1) : ℝ) + n.choose k * (hit deg a x : ℝ) := by
  unfold hit
  split <;> simp only [Nat.choose_succ_succ', Nat.cast_one, Nat.cast_zero, Nat.cast_add,
    mul_one, mul_zero, add_zero, add_comm]

theorem Bound.step {t : ℕ} {f : Block376 → ℕ} (h : Bound t f) (deg : Degree)
    (j : Fin 128) (a : Block376 → ℕ × ℕ)
    (ha : ∀ b x, a (replace j b x) = a b)
    (hf : ∀ b x, f (replace j b x) = f b) :
    Bound (t + 1) (fun b => f b + hit deg (a b) (prefixOf b j)) := by
  intro k
  cases k with
  | zero => simp only [moment_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, le_refl]
  | succ k =>
    have hw := weighted_hit deg j a (fun b => ((f b).choose k : ℝ))
      (fun _ => Nat.cast_nonneg _) ha (by intro b x; rw [hf])
    have hstep : moment (fun b => f b + hit deg (a b) (prefixOf b j)) (k + 1) ≤
        moment f (k + 1) + p * moment f k := by
      unfold moment
      simp only [update_choose, Finset.sum_add_distrib, add_div]
      rw [← mul_div_assoc]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right hw (Nat.cast_nonneg _))
    refine hstep.trans ((add_le_add (h (k + 1))
      (mul_le_mul_of_nonneg_left (h k) (by unfold p; positivity))).trans ?_)
    rw [Nat.choose_succ_succ', Nat.cast_add, pow_succ]
    exact le_of_eq (by ring)

def used (deg : Degree) (π : Policy) (t : ℕ) (b : Block376) : ℕ :=
  (runSteps deg π b t).2

/-- The two inputs of a pair are chosen together. The first request
may change the counter before the second prefix is consumed. -/
theorem pairs (deg : Degree) (π : Policy) (t : ℕ) (ht : t ≤ 64) :
    Bound (2 * t) (used deg π t) := by
  induction t with
  | zero =>
    intro k
    cases k with
    | zero => simp only [moment_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, le_refl]
    | succ k =>
      simp only [moment, used, runSteps, mul_zero, Nat.choose_zero_succ, Nat.cast_zero,
        Finset.sum_const_zero, zero_div, zero_mul, le_refl]
  | succ t ih =>
    let j : Fin 128 := ⟨2 * t, by omega⟩
    let l : Fin 128 := ⟨2 * t + 1, by omega⟩
    let q := fun b => π (runSteps deg π b t).1
    let a := fun b => ((q b).isigma, (q b).c0)
    let c := fun b => ((q b).isigma, (q b).c1)
    have hj : 2 * t ≤ j := le_rfl
    have hl : 2 * t ≤ l := by change 2 * t ≤ 2 * t + 1; omega
    have hjl : (j : ℕ) < l := Nat.lt_succ_self _
    have h₁ := (ih (by omega)).step deg j a
      (by intro b x; simp only [a, q, past deg π j b x t hj])
      (by intro b x; simp only [used, past deg π j b x t hj])
    have h₂ := h₁.step deg l c
      (by intro b x; simp only [c, q, past deg π l b x t hl])
      (by intro b x; simp only [a, q, used, past deg π l b x t hl, prefix_earlier l b x j hjl])
    have hmod : t % 64 = t := Nat.mod_eq_of_lt (by omega)
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by omega]
    convert h₂ using 1
    funext b
    simp only [used, runSteps, pair, hmod, one_count, j, l, a, c, q]

theorem block_moment (deg : Degree) (π : Policy) (k : ℕ) :
    moment (used deg π 64) k ≤ (Nat.choose 128 k : ℝ) * p ^ k :=
  pairs deg π 64 le_rfl k

/-- The uniform mean of the number of requests per block is at most
9/2048. This includes all requests after the reserve has been consumed. -/
theorem mean (deg : Degree) (π : Policy) :
    (∑ b : Block376, ((runSteps deg π b 64).2 : ℝ)) / (Fintype.card Block376 : ℝ) ≤
      9 / 2048 := by
  have h := block_moment deg π 1
  simp only [moment, used, Nat.choose_one_right, pow_one] at h
  exact h.trans (by norm_num [p])

/-- Markov's inequality applied to the number of k-element subsets of
the positions that trigger a request. -/
theorem probability (deg : Degree) (π : Policy) (k : ℕ) :
    dens (uniformBlock.map (fun b => decide (k ≤ (runSteps deg π b 64).2))) true ≤
      (Nat.choose 128 k : ℝ) * p ^ k := by
  rw [uniformBlock, dens_map_uniform]
  refine le_trans ?_ (block_moment deg π k)
  unfold moment used
  rw [← Nat.cast_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (Finset.sum_le_sum ?_)
  intro b _
  simp only [decide_eq_true_eq]
  split
  · exact Nat.choose_pos (by assumption)
  · exact Nat.zero_le _

theorem numerical : (Nat.choose 128 8 : ℝ) * p ^ 8 < 1 / 2 ^ 78 := by
  have h : Nat.choose 128 8 * 36 ^ 8 * 2 ^ 78 < (2 ^ 20) ^ 8 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 8 ≤ 128)]
    decide +kernel
  rw [p, div_pow, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

/-- The actual 376-byte model requests an eighth reserve word with
probability less than 2^(-78), for every adaptive policy. -/
theorem eighth (deg : Degree) (π : Policy) :
    dens (uniformBlock.map (fun b => decide (8 ≤ (runSteps deg π b 64).2))) true <
      1 / 2 ^ 78 :=
  (probability deg π 8).trans_lt numerical

end
end FalconQ64.Math.FullLeafRequests
