/-
Full paper, Appendix A.4–5. The self-adjoint diagonal transform gives
the tighter root estimate d_A / a_min. The resulting error budgets here
are expressed directly in Q64 grid units as in check80.py.
-/
import FalconQ64.Math.FullExpansionAdmission

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Precision
noncomputable section

open FalconQ64.Spec (isigmaBounds)
open FalconQ64.Spec.Tree (treeDegree isigmaScale)
open Spectrum (etaA aMin aMin_pos dAMax dAMax_nonneg gainCap)

variable {n : ℕ}

def etaStar (n : ℕ) : ℝ := etaA n + 7 * (Nat.log2 (n / 2) : ℝ) * uT
def delta (n : ℕ) : ℝ := etaStar n / (1 - etaStar n)

theorem eta_nonneg (n : ℕ) : 0 ≤ etaA n := div_nonneg (dAMax_nonneg n) (aMin_pos n).le

theorem root_bounds (hn : n = 512 ∨ n = 1024) :
    etaA n ≤ (if n = 512 then 74 else 444) * uT := by
  rw [etaA, div_le_iff₀ (aMin_pos _)]
  rcases hn with rfl | rfl
  · have h : 74 ≤ aMin 512 := le_trans (by norm_num) Spectrum.n512_A
    apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num [uT]))
    norm_num [dAMax, gainCap, Spectrum.u, uT]
  · have h : 37 ≤ aMin 1024 := le_trans (by norm_num) Spectrum.n1024_A
    apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num [uT]))
    norm_num [dAMax, gainCap, Spectrum.u, uT]

theorem eta_bounds (hn : n = 512 ∨ n = 1024) :
    0 ≤ etaA n ∧ etaA n ≤ etaStar n ∧ etaStar n ≤ (if n = 512 then 130 else 507) * uT := by
  have hu := te_uT_pos
  refine ⟨eta_nonneg _, by unfold etaStar; exact le_add_of_nonneg_right (by positivity), ?_⟩
  have h := root_bounds hn
  rcases hn with rfl | rfl
  · rw [etaStar, show Nat.log2 (512 / 2) = 8 by decide +kernel]
    norm_num at h ⊢
    linarith
  · rw [etaStar, show Nat.log2 (1024 / 2) = 9 by decide +kernel]
    norm_num at h ⊢
    linarith

theorem eta_le (hn : n = 512 ∨ n = 1024) : etaStar n ≤ 507 * uT :=
  (eta_bounds hn).2.2.trans (by split <;> norm_num [uT])

theorem delta_lt (hn : n = 512 ∨ n = 1024) :
    delta n < if n = 512 then 3 / 2 ^ 58 else 1 / 2 ^ 55 := by
  have hp : 0 < 1 - etaStar n := sub_pos.mpr ((eta_le hn).trans_lt (by norm_num [uT]))
  rw [delta, div_lt_iff₀ hp]
  have h := (eta_bounds hn).2.2
  unfold uT at h
  split_ifs at h ⊢ <;> linarith

/-- The diagonal lower bound is above 16 even at the largest
possible subproblem.  A final half-unit costs at most u/32. -/
theorem mean_rounding (hn : n = 512 ∨ n = 1024) (d : ℕ)
    (hd : d + 1 ≤ Nat.log2 (n / 2)) :
    uT / (2 * (12289 ^ 2 / (((n / 2) / 2 ^ (d + 1) : ℕ) * 16823))) ≤ uT / 32 := by
  let k := (n / 2) / 2 ^ (d + 1)
  have hk : 0 < k :=
    Nat.div_pos ((Nat.le_log2 (by omega : n / 2 ≠ 0)).mp hd) (by positivity)
  have hle : k ≤ 512 := (Nat.div_le_self _ _).trans (by omega)
  have hle' : (k : ℝ) ≤ 512 := by exact_mod_cast hle
  have hmin : (16 : ℝ) < 12289 ^ 2 / ((k : ℝ) * 16823) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith only [hle']
  refine div_le_div_of_nonneg_left te_uT_pos.le (by norm_num) ?_
  change (32 : ℝ) ≤ 2 * (12289 ^ 2 / ((k : ℝ) * 16823))
  linarith only [hmin]

/-- One level adds at most (1+η_*)(13/2+1/32)u < 7u. -/
theorem mean_increment (hn : n = 512 ∨ n = 1024) (d : ℕ)
    (hd : d + 1 ≤ Nat.log2 (n / 2)) (he : etaLevel (n / 2) (etaA n) d ≤ etaStar n) :
    etaLevel (n / 2) (etaA n) (d+1) ≤
        etaLevel (n / 2) (etaA n) d + (1 + etaStar n) * (13/2 + 1/32) * uT ∧
      (1 + etaStar n) * (13/2 + 1/32) * uT < 7 * uT := by
  have hu := te_uT_pos
  have h0 := (eta_nonneg n).trans (eta_bounds hn).2.1
  constructor
  · rw [etaLevel]
    have hh := mul_le_mul_of_nonneg_right (add_le_add_right he (1 : ℝ))
      (by positivity : 0 ≤ 13/2 * uT)
    linarith only [hh, mean_rounding hn d hd, mul_nonneg h0 hu.le]
  · apply mul_lt_mul_of_pos_right _ hu
    have h := eta_le hn
    norm_num [uT] at h
    linarith only [h]

theorem eta_by_depth (hn : n = 512 ∨ n = 1024) (d : ℕ) (hd : d ≤ Nat.log2 (n / 2)) :
    0 ≤ etaLevel (n / 2) (etaA n) d ∧
    etaLevel (n / 2) (etaA n) d ≤ etaA n + 7 * (d : ℝ) * uT := by
  have hu := te_uT_pos
  induction d with
  | zero => simp [etaLevel, eta_nonneg]
  | succ d ih =>
    obtain ⟨h0, h⟩ := ih (by omega)
    have hs : etaLevel (n / 2) (etaA n) d ≤ etaStar n := by
      refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hu.le))
      exact_mod_cast (by omega : d ≤ Nat.log2 (n / 2))
    have ⟨h1, h2⟩ := mean_increment hn d hd hs
    constructor
    · rw [etaLevel]
      positivity
    · rw [Nat.cast_succ]
      linarith only [h, h1, h2]

theorem every_level (hn : n = 512 ∨ n = 1024) (d : ℕ) (hd : d ≤ Nat.log2 (n / 2)) :
    0 ≤ etaLevel (n / 2) (etaA n) d ∧ etaLevel (n / 2) (etaA n) d ≤ etaStar n := by
  obtain ⟨h0, h1⟩ := eta_by_depth hn d hd
  refine ⟨h0, h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)) te_uT_pos.le))⟩
  exact_mod_cast hd

theorem scale (hn : n = 512 ∨ n = 1024) :
    |2 ^ 64 / (isigmaScale (treeDegree n) : ℝ) / sigmaSig n - 1| < 48 * uT := by
  rcases hn with rfl | rfl
  · exact (scale_ratio 512 (.inl rfl)).trans_lt (by norm_num [scaleTol, uT])
  obtain ⟨l1, l2⟩ := te_log2_bounds
  have hs : Real.sqrt ((1024 : ℕ) / 4 * 2 ^ 64 : ℝ) = 2 ^ 36 := by
    rw [show ((1024 : ℕ) / 4 * 2 ^ 64 : ℝ) = (2 ^ 36) ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]
  have harg : (4 * ((1024 : ℕ) : ℝ) * (1 + 2 ^ 36)) = 2 ^ 48 * (1 + 1 / 2 ^ 36) := by
    push_cast; field_simp; ring
  have hLg : Real.log (4 * ((1024 : ℕ) : ℝ) * (1 + Real.sqrt ((1024 : ℕ) / 4 * 2 ^ 64 : ℝ))) =
      48 * Real.log 2 + Real.log (1 + 1 / 2 ^ 36) := by
    rw [hs, harg, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  obtain ⟨x1, x2⟩ := te_log_one_add_bounds (1 / 2 ^ 36) (by positivity)
  have hws : (isigmaScale (treeDegree 1024) : ℝ) = 109548670169493017 := by
    simp [treeDegree, isigmaScale]
  rw [hws, sigmaSig, hLg]
  apply lt_of_le_of_lt _ (show 4799 / 100 * uT < 48 * uT by norm_num [uT])
  apply te_scale_finish _ _ (48 * (69314718055994530941 / 10 ^ 20) + 1 / 2 ^ 36 - (1 / 2 ^ 36) ^ 2)
    (48 * (69314718055994530943 / 10 ^ 20) + 1 / 2 ^ 36)
    _ (by norm_num) (by norm_num) (by linarith) (by linarith) (by norm_num [uT]) (by norm_num [uT])
  all_goals norm_num [uT]

theorem vmin_half (hn : n = 512 ∨ n = 1024) : 1 / 2 ≤ vMin n := by
  have hs : Real.sqrt 16823 ≤ 130 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  rw [vMin, le_div_iff₀ (by positivity)]
  rcases hn with rfl | rfl <;> norm_num [treeDegree, isigmaScale] <;> linarith

theorem inverse_width (hn : n = 512 ∨ n = 1024) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ etaStar n) :
    isigmaErr n η < 1037 * uT := by
  have hu := te_uT_pos
  have hb := h1.trans (eta_le hn)
  have hi := te_inv_sqrt_le η h0 (hb.trans (by norm_num [uT]))
  have ht : 1 + η / 2 + η ^ 2 ≤ 1 + 507 * uT / 2 + (507 * uT) ^ 2 := by
    linarith [pow_le_pow_left₀ h0 hb 2]
  have hh : uT / (2 * vMin n) ≤ uT := by
    apply div_le_self hu.le
    linarith [vmin_half hn]
  have hh' := mul_le_mul_of_nonneg_left (hi.trans ht) (show 0 ≤ 1 + 12 * uT by positivity)
  rw [isigmaErr, div_eq_mul_one_div (1 + _)]
  apply lt_of_le_of_lt (add_le_add (sub_le_sub hh' le_rfl) hh)
  norm_num [uT]

theorem reciprocal_factor (hn : n = 512 ∨ n = 1024) :
    1 / (1 - isigmaErr n (etaStar n)) < 1 + 1 / 2 ^ 49 := by
  obtain ⟨h0, h1, _⟩ := eta_bounds hn
  have h := inverse_width hn (h0.trans h1) le_rfl
  unfold uT at h
  rw [div_lt_iff₀ (by linarith)]
  linarith

theorem total : (48 * uT + 1037 * uT) / (1 - 1037 * uT) < 1086 * uT := by
  norm_num [uT]

end
end FalconQ64.Math.FullExpansion.Precision
