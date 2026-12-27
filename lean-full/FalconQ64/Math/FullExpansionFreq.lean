/-
Appendix A.7. Use only S, the determinant and the large coefficient
bounds for the initial estimates. In particular T ≤ 16823 must not be
assumed when proving that the rounded dual norm test implies it.
-/
import FalconQ64.Math.FullExpansionMetric

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Q32
noncomputable section

open FalconQ64.Spec.KeyDomain
open FalconQ64.Math.KeyCondition

variable {n : ℕ} {f g F G : Poly n}

def freq (f g : Poly n) : Vec (n / 2) :=
  fun p => if p.2 then eval f (zeta n p.1) else eval g (zeta n p.1)

/-- Conditions before the rounded dual-norm test. -/
structure Initial (f g F G : Poly n) : Prop where
  deg : n = 512 ∨ n = 1024
  ntru : negMul f G - negMul g F = qConst n
  boundF : ∀ i, |F i| ≤ 127
  boundG : ∀ i, |G i| ≤ 127
  norm_le : sqNorm f + sqNorm g ≤ 16822

theorem freq_sq (f g : Poly n) (j : Fin (n / 2)) :
    radius (freq f g) j ^ 2 = diag n f g j := by
  simp [radius_sq, freq, diag, Complex.sq_norm]

theorem freq_length_sq (hn : n = 512 ∨ n = 1024) (f g : Poly n) :
    length (freq f g) ^ 2 = ((n / 2 : ℕ) : ℝ) * ((sqNorm f : ℝ) + sqNorm g) := by
  rw [length_sq_radius]
  simp only [freq_sq]
  exact diag_sum (by omega) (deg_two_dvd hn) _ _

namespace Initial

variable (h : Initial f g F G)
include h

theorem firstNorm : length (freq f g) ≤ Real.sqrt (n / 2 : ℕ) * 130 := by
  have hS : (sqNorm f : ℝ) + sqNorm g ≤ 16822 := by exact_mod_cast h.norm_le
  rw [← sq_le_sq₀ (length_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by positivity),
    freq_length_sq h.deg]
  exact mul_le_mul_of_nonneg_left (by linarith : (sqNorm f : ℝ) + sqNorm g ≤ 130 ^ 2) (by positivity)

theorem det (j : ℕ) : (12289 : ℝ) ^ 2 ≤ diag n f g j * diag n F G j := by
  have hd := gram_det (show 0 < n by have := h.deg; omega) h.ntru j
  norm_num [q] at hd
  linarith [Complex.normSq_nonneg (eval (crossPoly f g F G) (zeta n j))]

theorem positive (j : ℕ) : 0 < diag n f g j := by
  by_contra! hz
  have h0 := mul_nonpos_of_nonpos_of_nonneg hz (diag_nonneg n F G j)
  linarith [h.det j]

theorem large_sum :
    ∑ j : Fin (n / 2), diag n F G j ≤ ((n / 2 : ℕ) : ℝ) * (2 * n * 127 ^ 2) := by
  have hb (z : Poly n) (hz : ∀ i, |z i| ≤ 127) :
      (sqNorm z : ℝ) ≤ n * 127 ^ 2 := by
    have hZ : sqNorm z ≤ (n : ℤ) * 127 ^ 2 := by
      unfold sqNorm
      calc ∑ i, z i ^ 2 ≤ ∑ _ : Fin n, (127 : ℤ) ^ 2 := by
              exact Finset.sum_le_sum fun i _ => by
                simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hz i) 2
        _ = _ := by simp
    exact_mod_cast hZ
  rw [diag_sum (show 0 < n by have := h.deg; omega) (deg_two_dvd h.deg)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [hb F h.boundF, hb G h.boundG]

theorem radius_lower (j : Fin (n / 2)) : 1 / 11 < radius (freq f g) j := by
  have h1 := h.det j
  have h2 := Finset.single_le_sum (f := fun i : Fin (n / 2) => diag n F G i)
    (fun i _ => diag_nonneg n F G i) (Finset.mem_univ j)
  have h3 : diag n F G j ≤ (512 : ℝ) * (2 * 1024 * 127 ^ 2) := by
    apply (h2.trans h.large_sum).trans
    have hd := h.deg
    have hn : (n : ℝ) ≤ 1024 := by exact_mod_cast (show n ≤ 1024 by omega)
    have hm : ((n / 2 : ℕ) : ℝ) ≤ 512 := by exact_mod_cast (show n / 2 ≤ 512 by omega)
    exact mul_le_mul hm (by linarith) (by positivity) (by norm_num)
  have h4 := mul_le_mul_of_nonneg_left h3 (diag_nonneg n f g j)
  rw [← freq_sq f g j] at h4 h1
  nlinarith [radius_nonneg (freq f g) j]

theorem total :
    (Real.sqrt (n / 2 : ℕ) * Real.sqrt (Tmean n f g)) ^ 2 =
      ∑ j : Fin (n / 2), ((12289 : ℝ) / radius (freq f g) j) ^ 2 := by
  have hm : 0 < ((n / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < n / 2 by have := h.deg; omega)
  have ht : 0 ≤ Tmean n f g := by
    unfold Tmean
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (h.positive j).le)
  rw [mul_pow, Real.sq_sqrt hm.le, Real.sq_sqrt ht, Tmean, ← mul_assoc, mul_one_div,
    div_self hm.ne', one_mul]
  simp only [div_pow, freq_sq, q, Nat.cast_ofNat]

theorem local_lower (j : Fin (n / 2)) :
    12289 ≤ Real.sqrt (n / 2 : ℕ) * Real.sqrt (Tmean n f g) * radius (freq f g) j := by
  have h0 : 0 < radius (freq f g) j := lt_trans (by norm_num) (h.radius_lower j)
  rw [← div_le_iff₀ h0, ← sq_le_sq₀ (by positivity) (by positivity), h.total]
  exact Finset.single_le_sum (f := fun i => ((12289 : ℝ) / radius (freq f g) i) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

theorem dual_sq : Real.sqrt (Tmean n f g) ^ 2 = Tmean n f g := by
  apply Real.sq_sqrt
  unfold Tmean
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (h.positive j).le)

theorem dual_bound : Tmean n f g ≤ 2 * n * 127 ^ 2 := by
  have hm : 0 < ((n / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < n / 2 by have := h.deg; omega)
  apply (mul_le_mul_iff_right₀ hm).mp
  rw [Tmean, ← mul_assoc, mul_one_div, div_self hm.ne', one_mul]
  apply le_trans _ h.large_sum
  refine Finset.sum_le_sum fun j _ => (div_le_iff₀ (h.positive j)).mpr ?_
  rw [mul_comm]
  simpa [q] using h.det j

end Initial

/-- The exact transform may use any frequency order and either of a
conjugate pair of roots. The norm proof uses only the combined magnitudes. -/
def Fourier (f g : Poly n) (x : Vec (n / 2)) : Prop :=
  ∃ e : Equiv.Perm (Fin (n / 2)), ∀ j, radius x j = radius (freq f g) (e j)

theorem Fourier.natural (f g : Poly n) : Fourier f g (freq f g) :=
  ⟨Equiv.refl _, fun _ => rfl⟩

theorem Fourier.length_eq {x : Vec (n / 2)} (hx : Fourier f g x) :
    length x = length (freq f g) := by
  obtain ⟨e, he⟩ := hx
  rw [← sq_eq_sq₀ (length_nonneg _) (length_nonneg _), length_sq_radius, length_sq_radius]
  simp only [he]
  exact Equiv.sum_comp e (fun j => radius (freq f g) j ^ 2)

namespace Initial

variable {x : Vec (n / 2)} (h : Initial f g F G) (hx : Fourier f g x)
include h hx

theorem slot_lower (j : Fin (n / 2)) : 1 / 11 < radius x j := by
  obtain ⟨e, he⟩ := hx
  rw [he]
  exact h.radius_lower _

theorem slot_local (j : Fin (n / 2)) :
    12289 ≤ Real.sqrt (n / 2 : ℕ) * Real.sqrt (Tmean n f g) * radius x j := by
  obtain ⟨e, he⟩ := hx
  rw [he]
  exact h.local_lower _

theorem slot_total :
    (Real.sqrt (n / 2 : ℕ) * Real.sqrt (Tmean n f g)) ^ 2 =
      ∑ j : Fin (n / 2), ((12289 : ℝ) / radius x j) ^ 2 := by
  obtain ⟨e, he⟩ := hx
  rw [h.total]
  simp only [he]
  exact (Equiv.sum_comp e (fun j => ((12289 : ℝ) / radius (freq f g) j) ^ 2)).symm

end Initial

end
end FalconQ64.Math.FullExpansion.Q32
