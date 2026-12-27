/-
Appendix C.4, the centered power remainder. The extremum of the rounding
contribution is obtained at the grid pivot clipped to the mass interval.
The baseline and central terms use R itself. Both secant comparisons
are made with convexity of the centered power remainder.
-/
import FalconQ64.Math.FullLeaf

set_option autoImplicit false

namespace FalconQ64.Math.FullLeaf

open DirectLeafMoment Finset

noncomputable section

/-- Centered power remainder at an integer order. -/
def rem (n : ℕ) (t : ℝ) : ℝ := t ^ n - 1 - n * (t - 1)


/-- The constant and linear terms are exactly the first two binomial terms. -/
theorem rem_binomial {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    rem n (1 + t) = ∑ i ∈ range (n - 1), t ^ (i + 2) * ↑(n.choose (i + 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [rem, add_comm 1 t, add_pow, sum_range_succ', sum_range_succ']
  simp only [one_pow, mul_one, Nat.add_sub_cancel, pow_zero, zero_add, pow_one,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one]
  ring

/-- Binomial expansion gives the larger value at the upper endpoint. -/
theorem rem_symmetric {n : ℕ} (hn : 2 ≤ n) {e : ℝ} (he : 0 ≤ e) :
    rem n (1 - e) ≤ rem n (1 + e) := by
  rw [sub_eq_add_neg, rem_binomial hn, rem_binomial hn]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact (le_abs_self _).trans_eq (by rw [abs_pow, abs_neg, abs_of_nonneg he])

theorem rem_nonneg {n : ℕ} (hn : 2 ≤ n) {e : ℝ} (he : 0 ≤ e) :
    0 ≤ rem n (1 + e) := by
  rw [rem_binomial hn]
  exact sum_nonneg fun i _ => mul_nonneg (pow_nonneg he _) (Nat.cast_nonneg _)

theorem rem_convex (n : ℕ) : ConvexOn ℝ (Set.Ici 0) (rem n) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := (convexOn_pow n).2 hx hy ha hb hab
  simp only [smul_eq_mul, rem] at h ⊢
  linarith only [h, hab, congrArg (fun r : ℝ => (n : ℝ) * r) hab]

/-- Convexity reduces any relative error in [-e,e] to the two endpoints. -/
theorem rem_upper {n : ℕ} {t e : ℝ} (hn : 2 ≤ n) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hl : 1 - e ≤ t) (hu : t ≤ 1 + e) : rem n t ≤ rem n (1 + e) := by
  have hl0 : 1 - e ∈ Set.Ici (0 : ℝ) := sub_nonneg.mpr he1
  have hh0 : 1 + e ∈ Set.Ici (0 : ℝ) := add_nonneg zero_le_one he
  exact ((rem_convex n).le_max_of_mem_Icc hl0 hh0 ⟨hl, hu⟩).trans_eq
    (max_eq_right (rem_symmetric hn he))

def pivot (u a lo hi : ℝ) : ℝ := min hi (max lo (u / a))

def floorRatio (u a x : ℝ) : ℝ := max 0 (a - u / x)

/-- The exact increment H_u(x*) = x* (R((α-u/x*)₊) - R(α)). -/
def increment (n : ℕ) (u a lo hi : ℝ) : ℝ :=
  let x := pivot u a lo hi
  let y := floorRatio u a x
  x * (rem n y - rem n a)

private def slope (n : ℕ) (a y : ℝ) : ℝ :=
  (n : ℝ) - ∑ i ∈ range n, y ^ i * a ^ (n - 1 - i)

private theorem rem_sub (n : ℕ) (a y : ℝ) :
    rem n y - rem n a = (a - y) * slope n a y := by
  unfold slope rem
  have e : (a - y) * (∑ i ∈ range n, y ^ i * a ^ (n - 1 - i)) = a ^ n - y ^ n := by
    rw [← neg_sub y a, neg_mul, mul_comm, geom_sum₂_mul]; ring
  rw [mul_sub (a - y), e]
  ring

private theorem slope_nonneg (n : ℕ) {a y : ℝ}
    (hy : 0 ≤ y) (hya : y ≤ a) (ha : a ≤ 1) : 0 ≤ slope n a y := by
  unfold slope
  rw [sub_nonneg]
  simpa using geom_mono n hy (hy.trans hya) (hya.trans ha) ha

private theorem floorRatio_le {u a x : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) (hx : 0 < x) :
    floorRatio u a x ≤ a :=
  max_le ha (sub_le_self _ (div_nonneg hu hx.le))

private theorem pivot_pos {u a lo hi : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi) :
    0 < pivot u a lo hi :=
  lt_min (hlo.trans_le hlh) (hlo.trans_le (le_max_left ..))

/-- At the clipped pivot, the ratio is as small as the actual ratio
can be. This maximizes the slope of the downward remainder. -/
private theorem pivot_ratio {u a lo hi x t : ℝ}
    (hu : 0 ≤ u) (ha : 0 < a) (hlo : 0 < lo) (hl : lo ≤ x) (hh : x ≤ hi)
    (ht : 0 ≤ t) (hx : a - u / x ≤ t) :
    floorRatio u a (pivot u a lo hi) ≤ t := by
  have hp : 0 < pivot u a lo hi := pivot_pos hlo (hl.trans hh)
  refine max_le ht ?_
  rcases le_total x (u / a) with h | h
  · have h1 : pivot u a lo hi ≤ u / a :=
      (min_le_right _ _).trans (max_le (hl.trans h) le_rfl)
    have h2 : a ≤ u / pivot u a lo hi := by
      rw [le_div_iff₀ hp, mul_comm]
      exact (le_div_iff₀ ha).1 h1
    linarith
  · have h1 : pivot u a lo hi ≤ x := (min_le_right _ _).trans (max_le hl h)
    exact (sub_le_sub_left (div_le_div_of_nonneg_left hu hp h1) _).trans hx

/-- At the clipped pivot, the amount removed from the mass reaches the
maximum of min(x a, u) over the interval. -/
private theorem pivot_removed {u a lo hi x t : ℝ}
    (ha : 0 < a) (hlo : 0 < lo) (hl : lo ≤ x) (hh : x ≤ hi)
    (ht : 0 ≤ t) (hx : a - u / x ≤ t) :
    x * (a - t) ≤ pivot u a lo hi * (a - floorRatio u a (pivot u a lo hi)) := by
  have hp : 0 < pivot u a lo hi := pivot_pos hlo (hl.trans hh)
  have hx0 := hlo.trans_le hl
  have h1 : x * (a - t) ≤ u := by
    rw [mul_comm, ← le_div_iff₀ hx0]; linarith
  have h2 : x * (a - t) ≤ hi * a := by
    calc x * (a - t) ≤ x * a := mul_le_mul_of_nonneg_left (by linarith) hx0.le
      _ ≤ hi * a := mul_le_mul_of_nonneg_right hh ha.le
  have h3 : x * (a - t) ≤ pivot u a lo hi * a := by
    rw [← div_le_iff₀ ha]
    exact le_min ((div_le_iff₀ ha).2 h2)
      ((div_le_div_of_nonneg_right h1 ha.le).trans (le_max_right ..))
  unfold floorRatio
  rcases le_total (a - u / pivot u a lo hi) 0 with h | h
  · rw [max_eq_left h, sub_zero]; exact h3
  · rw [max_eq_right h, sub_sub_cancel, mul_div_cancel₀ _ hp.ne']
    exact h1


/-- The positive parts in the interval implementation disappear exactly. -/
theorem increment_eq {n : ℕ} {u a lo hi : ℝ} (hu : 0 ≤ u) (ha : 0 < a)
    (ha1 : a ≤ 1) (hlo : 0 < lo) (hhi : 0 < hi) :
    increment n u a lo hi =
      let x := pivot u a lo hi
      let y := floorRatio u a x
      x * max 0 (y ^ n + n * max 0 (a - y) - a ^ n) := by
  have hp : 0 < pivot u a lo hi := lt_min hhi (hlo.trans_le (le_max_left ..))
  have hya := floorRatio_le hu ha.le hp
  have hy : 0 ≤ floorRatio u a (pivot u a lo hi) := le_max_left ..
  set y := floorRatio u a (pivot u a lo hi)
  have hS := slope_nonneg n hy hya ha1
  have hR : y ^ n + n * (a - y) - a ^ n = rem n y - rem n a := by unfold rem; ring
  change pivot u a lo hi * (rem n y - rem n a) =
    pivot u a lo hi * max 0 (y ^ n + n * max 0 (a - y) - a ^ n)
  rw [max_eq_right (sub_nonneg.2 hya), hR, rem_sub, max_eq_right (mul_nonneg (sub_nonneg.2 hya) hS)]

/-- Secant comparison for the downward error. This is applied with
y = (α-u/x)₊ and z = (α-u/x*)₊. -/
theorem rem_downward (n : ℕ) {a y z x p : ℝ}
    (hz : 0 ≤ z) (hzy : z ≤ y) (hya : y ≤ a) (ha : a ≤ 1)
    (hx : 0 ≤ x) (hxp : x * (a - y) ≤ p * (a - z)) :
    x * (rem n y - rem n a) ≤ p * (rem n z - rem n a) := by
  have hza := hzy.trans hya
  have hnon := mul_nonneg (sub_nonneg.mpr hza) (slope_nonneg n hz hza ha)
  have hdiff : 0 ≤ rem n z - rem n a := by rw [rem_sub]; exact hnon
  rcases hya.eq_or_lt with h|h
  · rw [h, sub_self, mul_zero]
    rcases hza.eq_or_lt with hz'|hz'
    · simp [hz']
    · have hp : 0 ≤ p := nonneg_of_mul_nonneg_left
        ((mul_nonneg hx (sub_nonneg.mpr hya)).trans hxp) (sub_pos.mpr hz')
      exact mul_nonneg hp hdiff
  have hz' := hzy.trans_lt h
  have hsec := (rem_convex n).secant_mono (a := a) (x := z) (y := y)
    (hz.trans hza) hz (hz.trans hzy) hz'.ne h.ne hzy
  rw [← neg_sub a z, ← neg_sub a y, div_neg, div_neg, neg_le_neg_iff] at hsec
  have he : x * (rem n y - rem n a) =
      x * (a - y) * ((rem n y - rem n a) / (a - y)) := by
    field_simp
  rw [he]
  refine (mul_le_mul_of_nonneg_left hsec (mul_nonneg hx (sub_nonneg.mpr hya))).trans ?_
  refine (mul_le_mul_of_nonneg_right hxp (div_nonneg hdiff (sub_nonneg.mpr hza))).trans_eq ?_
  field_simp

/-- H_u has its maximum at the threshold u/α clipped to the box. -/
theorem floor_max (n : ℕ) {u a lo hi x : ℝ}
    (hu : 0 ≤ u) (ha : 0 < a) (ha1 : a ≤ 1)
    (hlo : 0 < lo) (hl : lo ≤ x) (hh : x ≤ hi) :
    x * (rem n (floorRatio u a x) - rem n a) ≤ increment n u a lo hi := by
  unfold increment
  have hx := hlo.trans_le hl
  have ht : 0 ≤ floorRatio u a x := le_max_left ..
  have hr : a - u / x ≤ floorRatio u a x := le_max_right ..
  exact rem_downward n (le_max_left ..) (pivot_ratio hu ha hlo hl hh ht hr)
    (floorRatio_le hu ha.le hx) ha1 hx.le (pivot_removed ha hlo hl hh ht hr)

/-- One cell, using the two endpoints of the admissible likelihood interval. -/
theorem term_le {n : ℕ} {e u x q lo hi : ℝ} (hn : 2 ≤ n)
    (he : 0 ≤ e) (he1 : e < 1) (hu : 0 ≤ u)
    (hlo : 0 < lo) (hl : lo ≤ x) (hh : x ≤ hi) (hq : 0 ≤ q)
    (hqlo : (1 - e) * x - u ≤ q) (hqhi : q ≤ (1 + e) * x) :
    termF n x q ≤ x * rem n (1 + e) + increment n u (1 - e) lo hi := by
  have hx := hlo.trans_le hl
  set a := 1 - e with ea
  have ha : 0 < a := by linarith
  have ha1 : a ≤ 1 := by linarith
  have hy : 0 ≤ floorRatio u a x := le_max_left ..
  have hyq : floorRatio u a x ≤ q / x := by
    refine max_le (div_nonneg hq hx.le) ?_
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hx]
    linarith only [hqlo]
  have hq' := (div_le_iff₀ hx).mpr hqhi
  have hmax := (rem_convex n).le_max_of_mem_Icc (x := floorRatio u a x) (y := 1 + e)
    (z := q / x) hy (by exact add_nonneg zero_le_one he) ⟨hyq, hq'⟩
  rw [termF_eq n (by omega) hx]
  change x * rem n (q / x) ≤ _
  refine (mul_le_mul_of_nonneg_left hmax hx.le).trans ?_
  rw [mul_max_of_nonneg _ _ hx.le]
  refine max_le ?_ (le_add_of_nonneg_right ?_)
  · have hb : rem n a ≤ rem n (1 + e) := rem_symmetric hn he
    linarith only [floor_max n hu ha ha1 hlo hl hh, mul_le_mul_of_nonneg_left hb hx.le]
  · rw [increment_eq hu ha ha1 hlo (hx.trans_le hh)]
    exact mul_nonneg (pivot_pos hlo (hl.trans hh)).le (le_max_left ..)

/-- The secant slope out of 1 increases with E/x. This turns the local
central bound into the single value at the certified lower mass p₀. -/
theorem center_secant (n : ℕ) {x E p₀ : ℝ} (hp : 0 < p₀) (hpx : p₀ ≤ x) (hE : 0 ≤ E) :
    x * rem n (1 + E / x) ≤ p₀ * rem n (1 + E / p₀) := by
  have hx := hp.trans_le hpx
  rcases hE.eq_or_lt with h|h
  · simp [← h, rem]
  have ha : 1 < 1 + E / x := lt_add_of_pos_right _ (div_pos h hx)
  have hb : 1 < 1 + E / p₀ := lt_add_of_pos_right _ (div_pos h hp)
  have hsec := (rem_convex n).secant_mono (a := 1) (x := 1 + E / x) (y := 1 + E / p₀)
    (show (0 : ℝ) ≤ 1 from zero_le_one) (zero_le_one.trans ha.le) (zero_le_one.trans hb.le) ha.ne' hb.ne'
    (add_le_add_right (div_le_div_of_nonneg_left hE hp hpx) _)
  have h1 : rem n 1 = 0 := by simp [rem]
  rw [h1, sub_zero, sub_zero, add_sub_cancel_left, add_sub_cancel_left, div_div_eq_mul_div,
    div_div_eq_mul_div, div_le_div_iff_of_pos_right h] at hsec
  simpa only [mul_comm] using hsec

theorem center_le {n : ℕ} {x q E p₀ : ℝ} (hn : 2 ≤ n)
    (hp : 0 < p₀) (hpx : p₀ ≤ x) (hE : 0 ≤ E) (hnE : E < p₀)
    (hlo : x - q ≤ E) (hhi : q - x ≤ E) :
    termF n x q ≤ p₀ * rem n (1 + E / p₀) := by
  have hx := hp.trans_le hpx
  have hl : 1 - E / x ≤ q / x := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hx]; linarith
  have hh : q / x ≤ 1 + E / x := by
    rw [← sub_le_iff_le_add, ← sub_div, div_le_iff₀ hx]; linarith
  rw [termF_eq n (by omega) hx]
  exact (mul_le_mul_of_nonneg_left (rem_upper hn (div_nonneg hE hx.le)
    ((div_le_one hx).mpr (hnE.le.trans hpx)) hl hh) hx.le).trans (center_secant n hp hpx hE)

end
end FalconQ64.Math.FullLeaf
