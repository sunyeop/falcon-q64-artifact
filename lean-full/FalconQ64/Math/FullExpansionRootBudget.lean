/-
Rational certificates for the constants of Appendices A.3 and D.2–3.
All cutoffs used here are evaluated by the Lean kernel.
-/
import FalconQ64.Math.FullExpansionRootWeighted

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Root

open FalconQ64.Math.Spectrum
open FalconQ64.Math.FullExpansion.Precision (etaStar delta)

noncomputable section

variable {n : ℕ}

theorem U_bound (hn : n = 512 ∨ n = 1024) :
    uTop (halfN n) ≤ (if n = 512 then 164900625 else 328349357 : ℝ) / 1000000 := by
  rcases hn with rfl | rfl
  · rw [n512_N]
    exact n512_U.trans (by norm_num)
  · rw [n1024_N]
    exact n1024_U.trans (by norm_num)

theorem M_bound (hn : n = 512 ∨ n = 1024) :
    M n ≤ (if n = 512 then 92564212 else 261234202 : ℝ) := by
  apply le_of_sq_le_sq _ (by split <;> norm_num)
  rw [M_sq, aMax]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (U_bound hn) q_pos.le) (sq_nonneg _)) ?_
  rcases hn with rfl | rfl <;> norm_num [qR]

private theorem E_of {a b c d : ℝ} (h1 : tErr (stages n) ≤ a) (h2 : M n ≤ b)
    (h3 : Real.sqrt (halfN n) ≤ c) (h4 : fTwo (stages n) ≤ d) :
    E n ≤ a * b + c * d := by
  exact add_le_add (mul_le_mul h1 h2 (M_nonneg n) ((tErr_nonneg _).trans h1))
    (mul_le_mul h3 h4 (fTwo_nonneg _) ((Real.sqrt_nonneg _).trans h3))

theorem E_bound (hn : n = 512 ∨ n = 1024) :
    E n ≤ (if n = 512 then 524284300 else 1664585600 : ℝ) * Spectrum.u := by
  have h := M_bound hn
  rcases hn with rfl | rfl
  · have ht : tErr (stages 512) ≤ 566400001 / 100000000 * Spectrum.u := by
      rw [n512_k]
      exact n512_t.trans (by norm_num [Spectrum.u])
    have hf : fTwo (stages 512) ≤ 36 * Spectrum.u := by
      rw [n512_k]
      exact n512_f2.trans (by norm_num [Spectrum.u])
    have hs : Real.sqrt (halfN 512) ≤ 16 := by rw [n512_N]; norm_num [Real.sqrt_le_iff]
    exact (E_of ht h hs hf).trans (by norm_num [Spectrum.u])
  · have ht : tErr (stages 1024) ≤ 637200001 / 100000000 * Spectrum.u := by
      rw [n1024_k]
      exact n1024_t.trans (by norm_num [Spectrum.u])
    have hf : fTwo (stages 1024) ≤ 52 * Spectrum.u := by
      rw [n1024_k]
      exact n1024_f2.trans (by norm_num [Spectrum.u])
    have hs : Real.sqrt (halfN 1024) ≤ 23 := by rw [n1024_N]; norm_num [Real.sqrt_le_iff]
    exact (E_of ht h hs hf).trans (by norm_num [Spectrum.u])

theorem cross_range (hn : n = 512 ∨ n = 1024) : M n + E n < 2 ^ 29 := by
  refine lt_of_le_of_lt (add_le_add (M_bound hn) (E_bound hn)) ?_
  rcases hn with rfl | rfl <;> norm_num [Spectrum.u]

theorem eta_bound (hn : n = 512 ∨ n = 1024) :
    etaA n ≤ (if n = 512 then 72353 else 438192 : ℝ) / 1000 * Spectrum.u := by
  have he : etaA n = dAMax n * uTop (halfN n) / qR := by
    rw [etaA, aMin, div_div_eq_mul_div]
  rw [he]
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (U_bound hn) (dAMax_nonneg _)) q_pos.le) ?_
  rcases hn with rfl | rfl <;> norm_num [Spectrum.u, qR, dAMax, gainCap]

theorem delta_bound (hn : n = 512 ∨ n = 1024) :
    delta n ≤ (if n = 512 then 128354 else 501193 : ℝ) / 1000 * Spectrum.u := by
  have hden : 0 < 1 - etaStar n :=
    sub_pos.mpr ((Precision.eta_le hn).trans_lt (by norm_num [uT]))
  rw [delta, div_le_iff₀ hden, etaStar]
  have h := eta_bound hn
  rcases hn with rfl | rfl
  · rw [show Nat.log2 (512 / 2) = 8 by decide +kernel]
    norm_num [uT, Spectrum.u] at h ⊢
    linarith only [h]
  · rw [show Nat.log2 (1024 / 2) = 9 by decide +kernel]
    norm_num [uT, Spectrum.u] at h ⊢
    linarith only [h]

private theorem R_of {a b c d : ℝ} (hE : E n ≤ a) (hM : M n ≤ b)
    (hη : etaA n ≤ c) (h1 : c < 1) (hU : uTop (halfN n) ≤ d) :
    R n ≤ ((1 + lam) * a + (dAMax n / qR + lam) * b) / (qR * (1 - c)) +
      1414214 / 1000000 * phi * d := by
  have hp := phi_pos
  have hl := lam_pos
  have hq := q_pos
  have hd := dAMax_nonneg n
  have ha := (E_nonneg n).trans hE
  have hb := (M_nonneg n).trans hM
  have hs : Real.sqrt 2 ≤ 1414214 / 1000000 := by norm_num [Real.sqrt_le_iff]
  refine add_le_add ?_
    (mul_le_mul (mul_le_mul_of_nonneg_right hs hp.le) hU (uTop_pos _).le (by positivity))
  exact div_le_div₀ (by positivity)
    (add_le_add (mul_le_mul_of_nonneg_left hE (by positivity))
      (mul_le_mul_of_nonneg_left hM (by positivity)))
    (mul_pos hq (sub_pos.mpr h1)) (mul_le_mul_of_nonneg_left (sub_le_sub_left hη _) hq.le)

theorem R_bound (hn : n = 512 ∨ n = 1024) :
    R n < (if n = 512 then 76680 else 1000053 / 4 : ℝ) * Spectrum.u := by
  refine lt_of_le_of_lt (R_of (E_bound hn) (M_bound hn) (eta_bound hn)
    (by split <;> norm_num [Spectrum.u]) (U_bound hn)) ?_
  rcases hn with rfl | rfl <;> norm_num [Spectrum.u, qR, dAMax, gainCap, lam, xmax, phi]

theorem UR_bound (hn : n = 512 ∨ n = 1024) : uTop (halfN n) * R n < paper n := by
  have hu := U_bound hn
  have h := mul_le_mul hu (R_bound hn).le (R_nonneg hn) ((uTop_pos _).le.trans hu)
  refine lt_of_le_of_lt h ?_
  rcases hn with rfl | rfl
  · have he := Cert.ExpPoly.le_two_rpow_of_nat 25 (2 ^ 45) 4030 (by norm_num) (by decide +kernel)
    norm_num [Spectrum.u, paper] at he ⊢
    linarith only [he]
  · have he := Cert.ExpPoly.le_two_rpow_of_nat 21 (2 ^ 42) 3755 (by norm_num) (by decide +kernel)
    norm_num [Spectrum.u, paper] at he ⊢
    linarith only [he]

/-- The absolute error obtained from the weighted estimate is still
below one after multiplication by the largest square root of a diagonal. -/
theorem UR_scaled (hn : n = 512 ∨ n = 1024) :
    Real.sqrt (aMax n) * (uTop (halfN n) * R n) < 1 := by
  have hs : Real.sqrt (aMax n) ≤ 2 ^ 12 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by norm_num, ?_⟩
    rcases hn with rfl | rfl
    · exact n512_aMax.trans (by norm_num)
    · exact n1024_aMax.trans (by norm_num)
  have hp : paper n ≤ (2 : ℝ) ^ (-((12 : ℕ) : ℝ)) := by
    unfold paper
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    split <;> norm_num
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast] at hp
  calc
    _ ≤ 2 ^ 12 * (uTop (halfN n) * R n) :=
      mul_le_mul_of_nonneg_right hs (mul_nonneg (uTop_pos _).le (R_nonneg hn))
    _ < 2 ^ 12 * ((2 : ℝ) ^ 12)⁻¹ :=
      mul_lt_mul_of_pos_left ((UR_bound hn).trans_le hp) (by positivity)
    _ = 1 := by norm_num

/-- Sum of the per-level bounds below the root in Appendix D.3. -/
def B (n : ℕ) : ℝ := stages n * delta n + 16 * Spectrum.u * sRatio * (halfN n - 1 : ℝ)

def P (n : ℕ) : ℝ := if n = 512 then 90000 else 270000

theorem budget (hn : n = 512 ∨ n = 1024) :
    R n + B n < (if n = 512 then 83293 else 265717 : ℝ) * Spectrum.u := by
  unfold B
  have h := add_le_add (R_bound hn).le
    (add_le_add (mul_le_mul_of_nonneg_left (delta_bound hn)
      (Nat.cast_nonneg (stages n) : (0 : ℝ) ≤ _))
      (le_refl (16 * Spectrum.u * sRatio * (halfN n - 1 : ℝ))))
  refine lt_of_le_of_lt h ?_
  rcases hn with rfl | rfl <;>
    norm_num [n512_N, n512_k, n1024_N, n1024_k, Spectrum.u, sRatio]

theorem perturbation (hn : n = 512 ∨ n = 1024) {d : ℝ}
    (h0 : 0 ≤ d) (h : d ≤ (1 + d) * (R n + B n)) :
    d ≤ P n * Spectrum.u / (1 - P n * Spectrum.u) := by
  have hpu : R n + B n ≤ P n * Spectrum.u :=
    (budget hn).le.trans (by unfold P; split <;> norm_num [Spectrum.u])
  have hp : 0 < 1 - P n * Spectrum.u := by unfold P; split <;> norm_num [Spectrum.u]
  rw [le_div_iff₀ hp]
  linarith only [h, mul_le_mul_of_nonneg_left hpu (by positivity : 0 ≤ 1 + d)]

end
end FalconQ64.Math.FullExpansion.Root
