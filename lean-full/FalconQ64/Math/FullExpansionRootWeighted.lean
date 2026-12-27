/-
Weighted root operator estimate in Appendices A.3 and D.2. The
weight is a_j / q for the exact diagonal at this frequency.
-/
import FalconQ64.Math.FullExpansionRootEnergy
import FalconQ64.Math.FullExpansionRootDivision

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Root

open FalconQ64.Spec FalconQ64.Spec.KeyDomain
open FalconQ64.Math.Spectrum
open FalconQ64.Spec.Spectrum (Table126)
open FalconQ64.Cert.Twiddle (TwiddleClose)

noncomputable section

variable {n : ℕ} {f g F G : Poly n}

def R (n : ℕ) : ℝ :=
  ((1 + lam) * E n + (dAMax n / qR + lam) * M n) / (qR * (1 - etaA n)) +
    Real.sqrt 2 * phi * uTop (halfN n)

theorem q_pos : 0 < qR := by norm_num [qR]

theorem margin (hn : n = 512 ∨ n = 1024) : 0 < 1 - etaA n := by
  obtain ⟨h, _⟩ := diagA_margin n hn
  rw [etaA, sub_pos, div_lt_one (aMin_pos _)]
  linarith

theorem R_nonneg (hn : n = 512 ∨ n = 1024) : 0 ≤ R n := by
  have := margin hn
  have := q_pos
  have := E_nonneg n
  have := M_nonneg n
  have := lam_pos
  have := dAMax_nonneg n
  have := phi_pos
  have := uTop_pos (halfN n)
  unfold R
  positivity

private theorem weighted_of {a d : ℝ} {r b Q : ℂ} (hn : n = 512 ∨ n = 1024)
    (ha : 0 < a) (hmax : a ≤ aMax n) (hd : (1 - etaA n) * a ≤ d)
    (h1 : ‖Q - b‖ * d ≤ E n + dAMax n * (M n / qR))
    (h2 : ‖Q‖ * d ≤ M n + E n)
    (h3 : ‖r - Q‖ ≤ lam * ‖Q‖ + Real.sqrt 2 * phi) :
    a / qR * ‖r - b‖ ≤ R n := by
  have hq := q_pos
  have hη := margin hn
  have hd0 := (mul_pos hη ha).trans_le hd
  let X := (1 + lam) * E n + (dAMax n / qR + lam) * M n
  have heq : X = E n + dAMax n * (M n / qR) + lam * (M n + E n) := by
    unfold X
    ring
  have hx : 0 ≤ X := by
    have := E_nonneg n
    have := M_nonneg n
    have := lam_pos
    have := dAMax_nonneg n
    unfold X
    positivity
  have he : ‖r - b‖ ≤ X / d + Real.sqrt 2 * phi := by
    rw [← sub_le_iff_le_add, le_div_iff₀ hd0, heq]
    have ht := mul_le_mul_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub r Q b) hd0.le
    linarith only [ht, h1, mul_le_mul_of_nonneg_left h2 lam_pos.le,
      mul_le_mul_of_nonneg_right h3 hd0.le]
  have hw : a / qR / d ≤ 1 / (qR * (1 - etaA n)) := by
    rw [div_div, div_le_div_iff₀ (mul_pos hq hd0) (mul_pos hq hη)]
    linarith only [mul_le_mul_of_nonneg_left hd hq.le]
  have ht : a / qR ≤ uTop (halfN n) := by
    rw [div_le_iff₀ hq, mul_comm]
    exact hmax
  refine le_trans (mul_le_mul_of_nonneg_left he (by positivity)) ?_
  rw [mul_add, show a / qR * (X / d) = X * (a / qR / d) by ring,
    mul_comm (a / qR) (Real.sqrt 2 * phi)]
  have hf := phi_pos
  change _ ≤ X / (qR * (1 - etaA n)) + _
  exact add_le_add ((mul_le_mul_of_nonneg_left hw hx).trans_eq (by ring))
    (mul_le_mul_of_nonneg_left ht (by positivity))

theorem weighted (T : Table126) (ht : TwiddleClose T) (hk : KeyCond n f g F G)
    (D : ℕ → ℤ) (hd : DiagClose f g D) (j : ℕ) (hj : j < n / 2) :
    slotDiag f g j / qR *
      ‖stored n (keySpectrumD T D f g F G).roots j - slotMult f g (crossPoly f g F G) j‖ ≤ R n := by
  let Q := cHat T f g F G j / (aHatD D j : ℂ)
  obtain ⟨_, hre, him⟩ := keySpectrumD_parts T D f g F G j hj
  rw [stored, hre, him]
  obtain ⟨hl, hu⟩ := slotDiag_bounds hk j hj
  have ha := (aMin_pos n).trans_le hl
  obtain ⟨_, _, hlo, hη⟩ := gram_range_close hk D hd j hj
  have hhat := (mul_pos hη ha).trans_le hlo
  have he := entry (a := fun i => ‖cHat T f g F G i - slotB f g F G i‖)
    hj (transform T ht hk)
  have hb := entry (a := fun i => ‖slotB f g F G i‖) hj (energy hk).1
  have hm := entry (a := fun i => qR * ‖slotMult f g (crossPoly f g F G) i‖) hj (energy hk).2
  refine weighted_of (Q := Q) hk.deg ha hu hlo ?_ ?_ (quotient T hk D hd j hj)
  · apply (slot_quot_close T hk D hd j hj).trans
    refine add_le_add he (mul_le_mul_of_nonneg_left ?_ (dAMax_nonneg n))
    change qR * ‖slotB f g F G j / (slotDiag f g j : ℂ)‖ ≤ M n at hm
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, mul_comm] at hm
    exact (le_div_iff₀ q_pos).mpr hm
  · unfold Q
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hhat, div_mul_cancel₀ _ hhat.ne']
    linarith only [norm_sub_norm_le (cHat T f g F G j) (slotB f g F G j), hb, he]

theorem spectrum_weighted (T : Table126) (ht : TwiddleClose T) (hk : KeyCond n f g F G)
    (j : ℕ) (hj : j < n / 2) :
    slotDiag f g j / qR *
      ‖stored n (keySpectrum T f g F G).roots j - slotMult f g (crossPoly f g F G) j‖ ≤ R n :=
  weighted T ht hk _ (diagClose_gramWords _ SelfAdjoint.refConsts_close hk) j hj

theorem unweighted {x : ℝ} (hk : KeyCond n f g F G) (j : ℕ) (hj : j < n / 2)
    (hx : 0 ≤ x) (h : slotDiag f g j / qR * x ≤ R n) : x ≤ uTop (halfN n) * R n := by
  have hu := uTop_pos (halfN n)
  have hl := (slotDiag_bounds hk j hj).1
  have hq : 1 / uTop (halfN n) ≤ slotDiag f g j / qR := by
    rw [le_div_iff₀ q_pos, one_div, inv_mul_eq_div]
    exact hl
  have he := (mul_le_mul_of_nonneg_right hq hx).trans h
  rwa [one_div, inv_mul_le_iff₀ hu] at he

end
end FalconQ64.Math.FullExpansion.Root
