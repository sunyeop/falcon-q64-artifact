/-
Appendix B.3.  The real-variable part of the arithmetic certificate.
Here a = log₂(m) − 2, k = 2^a and the table slot is k+j with j < k.
-/
import FalconQ64.Cert.FullProjection
import FalconQ64.Math.Gram
import FalconQ64.Spec.Walk
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option autoImplicit false

namespace FalconQ64.Math.FullProjection

open FalconQ64.Cert.FullProjection
open FalconQ64.Spec.KeyDomain (bitRev)
open FalconQ64.Spec.Spectrum (twiddleNum)
open FalconQ64.Spec.Walk (theta)
open Real

def degree (a : ℕ) : ℕ := 4 * 2 ^ a

noncomputable def paperAngle (a j : ℕ) : ℝ :=
  π * ((4 * bitRev (a+1) (2*j) + 1 : ℕ) : ℝ) / degree a

theorem slot {a j : ℕ} (ha : a ≤ 8) (hj : j < 2 ^ a) :
    1 ≤ 2 ^ a + j ∧ 2 ^ a + j < 512 ∧ Nat.log2 (2 ^ a + j) = a := by
  have h := Nat.pow_le_pow_right (by norm_num : 0 < 2) ha
  have h₁ : 0 < 2 ^ a := by positivity
  refine ⟨by omega, by omega, (Nat.log2_eq_iff (by omega)).mpr ⟨by omega, ?_⟩⟩
  rw [pow_succ]
  omega

theorem theta_eq {a j : ℕ} (ha : a ≤ 8) (hj : j < 2 ^ a) :
    theta (2 ^ a + j) = paperAngle a j := by
  rw [theta, twiddleNum, (slot ha hj).2.2, Nat.add_sub_cancel_left, paperAngle,
    Gram.bitRev_double]
  have hd : (0 : ℝ) < degree a := by unfold degree; positivity
  have h₁ : (2 : ℝ) ^ (8-a) * degree a = 1024 := by
    unfold degree
    push_cast
    rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel ha]
    norm_num
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_eq_div_iff (by norm_num) hd.ne']
  calc
    _ = π * ((4 * bitRev a j + 1 : ℕ) : ℝ) * (2 ^ (8-a) * (degree a : ℝ)) := by ring
    _ = _ := by rw [h₁]

private theorem cos_bound {δ t : ℝ} (hp : 0 ≤ δ) (hl : δ ≤ t) (hu : t ≤ π - δ) :
    |cos t| ≤ cos δ := by
  rw [abs_le]
  constructor
  · have h := cos_le_cos_of_nonneg_of_le_pi hp (by linarith : π - t ≤ π)
      (by linarith : δ ≤ π - t)
    rw [cos_pi_sub] at h
    linarith
  · exact cos_le_cos_of_nonneg_of_le_pi hp (by linarith) hl

private theorem coord_bound {m A : ℝ} (hm : 4 ≤ m) (hl : 1 ≤ A) (hu : A ≤ m - 1)
    (hs : 2*A + 2 ≤ m ∨ m + 2 ≤ 2*A) :
    |cos (π*A/m)| ≤ cos (π/m) ∧ |sin (π*A/m)| ≤ cos (π/m) := by
  have hm0 : 0 < m := by linarith
  have hp := pi_pos
  let δ := π/m
  let t := π*A/m
  have hd : 0 ≤ δ := by unfold δ; positivity
  have he : t = δ*A := by unfold t δ; ring
  have hp' : π = δ*m := (div_mul_cancel₀ π hm0.ne').symm
  have h₁ : δ ≤ t := by rw [he]; nlinarith
  have h₂ : t ≤ π - δ := by
    rw [he]
    linarith only [hp', mul_le_mul_of_nonneg_left hu hd]
  have h₃ : δ ≤ |π/2 - t| := by
    rcases hs with hs | hs
    · exact le_trans (by linarith only [he,hp',mul_le_mul_of_nonneg_left hs hd])
        (le_abs_self (π/2 - t))
    · exact le_trans (by linarith only [he,hp',mul_le_mul_of_nonneg_left hs hd])
        (neg_le_abs (π/2 - t))
  have h₄ : |π/2 - t| ≤ π - δ := by rw [abs_le]; constructor <;> linarith
  have h := cos_bound hd h₃ h₄
  rw [cos_abs, cos_pi_div_two_sub] at h
  exact ⟨cos_bound hd h₁ h₂, h⟩

/-- The odd multiple 4r+1 stays at least π/m from either axis. -/
theorem coordinate (a j : ℕ) :
    |cos (paperAngle a j)| ≤ cos (π / degree a) ∧
    |sin (paperAngle a j)| ≤ cos (π / degree a) := by
  rw [paperAngle, Gram.bitRev_double]
  have hr := Gram.bitRev_lt a j
  have hk : 0 < 2 ^ a := by positivity
  apply coord_bound
  · exact_mod_cast (show 4 ≤ degree a by unfold degree; omega)
  · exact_mod_cast (show 1 ≤ 4 * bitRev a j + 1 by omega)
  · rw [le_sub_iff_add_le]
    exact_mod_cast (show 4 * bitRev a j + 1 + 1 ≤ degree a by unfold degree; omega)
  · exact_mod_cast (show 2 * (4 * bitRev a j + 1) + 2 ≤ degree a ∨
      degree a + 2 ≤ 2 * (4 * bitRev a j + 1) by unfold degree; omega)

/-- Concavity of sine on [0, π/2], applied at π/(2m). -/
theorem cosine_gap {m : ℝ} (hm : 4 ≤ m) :
    cos (π/m) ≤ 1 - 2 / m^2 := by
  have hm0 : 0 < m := by linarith
  have hp := pi_pos
  have hh := mul_le_sin (by positivity : 0 ≤ π / (2*m))
    (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith : π / (2*m) ≤ π/2)
  rw [show 2 / π * (π / (2*m)) = 1 / m by field_simp] at hh
  have hs := pow_le_pow_left₀ (by positivity) hh 2
  rw [div_pow, one_pow] at hs
  have hc : π / m = 2 * (π / (2*m)) := by ring
  rw [hc, cos_two_mul, show 2 / m^2 = 2 * (1 / m^2) by ring]
  linarith only [hs,sin_sq_add_cos_sq (π / (2*m))]

theorem gap {a : ℕ} (ha : a ≤ 8) :
    cos (π / degree a) + u ≤ 1 - 2 / (degree a : ℝ)^2 + u ∧
    1 - 2 / (degree a : ℝ)^2 + u < 1 := by
  have hl : (4 : ℝ) ≤ degree a := by
    have hk : 0 < 2 ^ a := by positivity
    exact_mod_cast (show 4 ≤ degree a by unfold degree; omega)
  have hu : (degree a : ℝ) ≤ 1024 := by
    have h := Nat.pow_le_pow_right (by norm_num : 0 < 2) ha
    exact_mod_cast (show degree a ≤ 1024 by unfold degree; omega)
  refine ⟨add_le_add_left (cosine_gap hl) _, ?_⟩
  have h : u < 2 / (degree a : ℝ)^2 := by
    rw [u, lt_div_iff₀ (by nlinarith)]
    linarith only [pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ degree a) hu 2]
  linarith

/-- The perpendicular and parallel contributions are orthogonal. -/
theorem identity (x y b κ : ℝ) :
    (x-κ)^2 + (y-b*κ)^2 =
    (y-b*x)^2 / (1+b^2) + (1+b^2) * ((x+b*y)/(1+b^2)-κ)^2 := by
  have h : 0 < 1 + b^2 := by positivity
  field_simp
  ring

theorem projection_bound {x y b κ : ℝ} (hb : |b| ≤ 1)
    (hy : |y-b*x| ≤ u/2) (hκ : |κ-(x+b*y)/(1+b^2)| ≤ u/2) :
    (x-κ)^2 + (y-b*κ)^2 ≤ 3*u^2/4 ∧ |κ| ≤ |x| + u := by
  have hb' := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs, one_pow] at hb'
  have hd : 1 ≤ 1+b^2 := by nlinarith
  have hp : |(x+b*y)/(1+b^2)-x| ≤ u/2 := by
    rw [show (x+b*y)/(1+b^2)-x = b*(y-b*x)/(1+b^2) by
          have : 0 < 1+b^2 := by positivity
          field_simp
          ring, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1+b^2), abs_mul]
    exact (div_le_self (by positivity) hd).trans
      ((mul_le_of_le_one_left (abs_nonneg _) hb).trans hy)
  constructor
  · rw [identity]
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) hy 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) hκ 2
    rw [sq_abs] at h₁
    rw [abs_sub_comm, sq_abs] at h₂
    have h₃ := mul_le_mul (by linarith : 1+b^2 ≤ 2) h₂ (sq_nonneg _) (by norm_num)
    linarith only [(div_le_self (sq_nonneg _) hd).trans h₁,h₃]
  · have h₁ := abs_sub_abs_le_abs_sub κ ((x+b*y)/(1+b^2))
    have h₂ := abs_sub_abs_le_abs_sub ((x+b*y)/(1+b^2)) x
    linarith only [h₁,h₂,hκ,hp]

end FalconQ64.Math.FullProjection
