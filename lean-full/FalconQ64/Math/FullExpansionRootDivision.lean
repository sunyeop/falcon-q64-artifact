/-
The componentwise division estimate of Appendix B.1, followed by the
numerical relaxation used in Appendix A.3 for the weighted operator.
-/
import FalconQ64.Math.FullExpansionRoot

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Root

open FalconQ64.Spec FalconQ64.Spec.KeyDomain
open FalconQ64.Math.Spectrum
open FalconQ64.Spec.Spectrum (Table126 newtonPrepare newtonRoundRoot fftTo fftDepth)

noncomputable section

def xmax : ℝ := 2 * (1 + 2 * Spectrum.u)
def lam : ℝ := (2 + xmax) * Spectrum.u
def phi : ℝ := Spectrum.u * (xmax + 1 / 2)

theorem lam_pos : 0 < lam := by norm_num [lam, xmax, Spectrum.u]
theorem phi_pos : 0 < phi := by norm_num [phi, xmax, Spectrum.u]

/-- The one-sided floor errors in both normalizations, including a
negative cross word. -/
private theorem shift (z : ℤ) (e : ℕ) :
    ((z / 2 ^ e : ℤ) : ℝ) / 2 ^ 64 ≤ z / (2 ^ 64 * 2 ^ e) ∧
    (z : ℝ) / (2 ^ 64 * 2 ^ e) < ((z / 2 ^ e : ℤ) : ℝ) / 2 ^ 64 + Spectrum.u := by
  have hlo : ((z / 2 ^ e : ℤ) : ℝ) * 2 ^ e ≤ z := by
    exact_mod_cast Int.ediv_mul_le z (by positivity : (2 : ℤ) ^ e ≠ 0)
  have hhi : (z : ℝ) < (((z / 2 ^ e : ℤ) : ℝ) + 1) * 2 ^ e := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self z (by positivity : 0 < (2 : ℤ) ^ e)
  unfold Spectrum.u
  constructor <;> field_simp <;> linarith

/-- Appendix B.1, with the actual residual bound and both discarded
fractions retained until the component estimate. -/
private theorem component (t v x w b Q R : ℝ) (ht : 1 / 2 ≤ t)
    (hd : |1 - t * x| ≤ NewtonRoot.dBound 5) (hv : t ≤ v ∧ v < t + Spectrum.u)
    (hw : w ≤ b ∧ b < w + Spectrum.u) (hq : b = v * Q) (hr : |R - x * w| ≤ Spectrum.u / 2) :
    let d₅ := NewtonRoot.dBound 5
    let xMax := 2 * (1 + d₅)
    |R - Q| ≤ (d₅ + Spectrum.u * xMax) * |Q| + Spectrum.u * (xMax + 1 / 2) :=
  NewtonRoot.comp_real_dBound x t v w b Q R _ Spectrum.u ht hv.1 hv.2 hd
    (NewtonRoot.dBound_five_lt.trans (by norm_num [NewtonRoot.uN])) hw.1 hw.2 hq hr

/-- The last displayed inequality of Appendix B.1, before replacing
`d₅` by `2u`. It applies to either signed component of the numerator. -/
theorem word_dBound (c : ℤ) (D : ℕ) (h1 : 16 * 2 ^ 64 < D) (h2 : D < 2 ^ 88) :
    let d₅ := NewtonRoot.dBound 5
    let xMax := 2 * (1 + d₅)
    |(newtonRoundRoot c (newtonPrepare D) : ℝ) / 2 ^ 64 - (c : ℝ) / D| ≤
      (d₅ + Spectrum.u * xMax) * |(c : ℝ) / D| + Spectrum.u * (xMax + 1 / 2) := by
  let r := newtonPrepare D
  let t := D / 2 ^ r.e
  let w := c / 2 ^ r.e
  have hv := shift D r.e
  have heq : ((D : ℤ) / 2 ^ r.e) = (t : ℤ) := by
    unfold t
    push_cast
    rfl
  rw [heq] at hv
  push_cast at hv
  obtain ⟨_, _, hlo, _, hd⟩ := NewtonRoot.newton_prepare_dBound D h1 h2
  have ht : 1 / 2 ≤ (t : ℝ) / 2 ^ 64 := by
    have hh : (2 : ℝ) ^ 63 ≤ t := by exact_mod_cast hlo
    linarith
  have hD : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  refine component ((t : ℝ) / 2 ^ 64) (D / (2 ^ 64 * 2 ^ r.e : ℝ)) (r.x / (2 ^ 64 : ℝ))
    (w / (2 ^ 64 : ℝ)) (c / (2 ^ 64 * 2 ^ r.e : ℝ)) _ _ ht hd hv (shift c r.e) ?_ ?_
  · field_simp
  · have he := NewtonRoot.roundWord_err_u (w * r.x)
    rw [show ((w * r.x : ℤ) : ℝ) / 2 ^ 64 / 2 ^ 64 =
      (r.x : ℝ) / 2 ^ 64 * ((w : ℝ) / 2 ^ 64) by push_cast; ring] at he
    exact he

/-- The constants in the numerical budget (check80.py) dominate
both coefficients in the symbolic estimate. -/
theorem dBound_coefficients :
    let d₅ := NewtonRoot.dBound 5
    let xMax := 2 * (1 + d₅)
    d₅ + Spectrum.u * xMax < lam ∧ Spectrum.u * (xMax + 1 / 2) < phi := by
  have hd : NewtonRoot.dBound 5 < 2 * Spectrum.u := NewtonRoot.dBound_five_lt
  have hu : 0 < Spectrum.u := by norm_num [Spectrum.u]
  have hx : 2 * (1 + NewtonRoot.dBound 5) < xmax := by unfold xmax; linarith only [hd]
  constructor
  · rw [lam, add_mul, mul_comm xmax]
    exact add_lt_add hd (mul_lt_mul_of_pos_left hx hu)
  · exact mul_lt_mul_of_pos_left (add_lt_add_left hx _) hu

/-- The componentwise estimate used by the weighted root bound. -/
theorem word (c : ℤ) (D : ℕ) (h1 : 16 * 2 ^ 64 < D) (h2 : D < 2 ^ 88) :
    |(newtonRoundRoot c (newtonPrepare D) : ℝ) / 2 ^ 64 - (c : ℝ) / D| ≤
      lam * |(c : ℝ) / D| + phi := by
  obtain ⟨hl, hp⟩ := dBound_coefficients
  exact (word_dBound c D h1 h2).trans
    (add_le_add (mul_le_mul_of_nonneg_right hl.le (abs_nonneg _)) hp.le)

theorem quotient (T : Table126) {n : ℕ} {f g F G : Poly n}
    (hk : KeyCond n f g F G) (D : ℕ → ℤ) (hd : DiagClose f g D) (j : ℕ) (hj : j < n / 2) :
    let Q := cHat T f g F G j / (aHatD D j : ℂ)
    ‖rootHatD T D (f := f) (g := g) (F := F) (G := G) j - Q‖ ≤
      lam * ‖Q‖ + Real.sqrt 2 * phi := by
  let b := (fftTo T (extend (crossPoly f g F G)) (fftDepth n) 0 1).getD j (0, 0)
  obtain ⟨hlo, hhi, _, _⟩ := gram_range_close hk D hd j hj
  obtain ⟨hre, him, _⟩ := slotD_fields (D j) b hlo hhi
  have hcomp (c : ℤ) :
      |(newtonRoundRoot c (newtonPrepare (D j).toNat) : ℝ) / 2 ^ 64 -
        (c : ℝ) / 2 ^ 64 / aHatD D j| ≤ lam * |(c : ℝ) / 2 ^ 64 / aHatD D j| + phi := by
    have he := word c (D j).toNat (by omega) (by omega)
    have hcast : ((D j).toNat : ℝ) = (D j : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ D j)
    rw [hcast] at he
    unfold aHatD
    rw [div_div_div_cancel_right₀ (by positivity : (2 : ℝ) ^ 64 ≠ 0)]
    exact he
  intro Q
  apply norm_newton _ _ _ _ lam_pos.le phi_pos.le
  · rw [show (rootHatD T D (f := f) (g := g) (F := F) (G := G) j).re =
      ((Spec.Spectrum.evaluateSlotD (D j) b).re : ℝ) / 2 ^ 64 from rfl, hre]
    unfold Q
    rw [Complex.div_ofReal_re]
    exact hcomp b.1
  · rw [show (rootHatD T D (f := f) (g := g) (F := F) (G := G) j).im =
      ((Spec.Spectrum.evaluateSlotD (D j) b).im : ℝ) / 2 ^ 64 from rfl, him]
    unfold Q
    rw [Complex.div_ofReal_im]
    exact hcomp b.2

end
end FalconQ64.Math.FullExpansion.Root
