/-
A two-point transfer bound extends to arbitrary laws of public environments.
The hypothesis on the ideal event is required only after integration.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace FalconQ64.Math.FullMixture

open MeasureTheory Filter

variable {Ω : Type*} {G : Ω → Prop} {p r : Ω → ℝ} {P R : ℝ}

/-- Every two-point choice of a common environment satisfies the transfer.
The weight t is on y. -/
def PairTransfer (G : Ω → Prop) (p r : Ω → ℝ) (P R : ℝ) : Prop :=
  ∀ x, G x → ∀ y, G y → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    (1 - t) * p x + t * p y ≤ P → (1 - t) * r x + t * r y ≤ R

theorem PairTransfer.point (h : PairTransfer G p r P R) {x : Ω} (hx : G x)
    (he : p x ≤ P) : r x ≤ R := by
  simpa using h x hx x hx 0 le_rfl zero_le_one (by simpa using he)

/-- Mixing x and y to hit P exactly bounds the slope of every
above-threshold point by the slope at every below-threshold point. -/
theorem PairTransfer.slope (h : PairTransfer G p r P R) {x y : Ω}
    (hx : G x) (hy : G y) (hl : p x < P) (hu : P < p y) :
    (r y - R) / (p y - P) ≤ (R - r x) / (P - p x) := by
  have hd := sub_pos.mpr (hl.trans hu)
  let t := (P - p x) / (p y - p x)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl.le) hd.le
  have hk : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  have he : (1 - t) * p x + t * p y = P := by
    unfold t
    field_simp
    ring
  have hr := h x hx y hy t ht hk he.le
  have hleft : 1 - t = (p y - P) / (p y - p x) := by
    unfold t
    field_simp
    ring
  rw [hleft] at hr
  unfold t at hr
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hd] at hr
  rw [div_le_div_iff₀ (sub_pos.mpr hu) (sub_pos.mpr hl)]
  linarith

/-- A common affine upper bound whenever at least one environment lies
strictly below the ideal threshold. -/
theorem PairTransfer.affine (h : PairTransfer G p r P R)
    (low : ∃ x, G x ∧ p x < P) :
    ∃ m : ℝ, 0 ≤ m ∧ ∀ x, G x → r x ≤ R + m * (p x - P) := by
  let S : Set ℝ := {u | u = 0 ∨ ∃ y, G y ∧ P < p y ∧ u = (r y - R) / (p y - P)}
  have h0 : 0 ∈ S := Or.inl rfl
  have hupper (x : Ω) (hx : G x) (hl : p x < P) :
      (R - r x) / (P - p x) ∈ upperBounds S := by
    rintro u (rfl | ⟨y, hy, hu, rfl⟩)
    · exact div_nonneg (sub_nonneg.mpr (h.point hx hl.le)) (sub_nonneg.mpr hl.le)
    · exact h.slope hx hy hl hu
  obtain ⟨y, hy, hl⟩ := low
  have hb : BddAbove S := ⟨_, hupper y hy hl⟩
  refine ⟨sSup S, le_csSup hb h0, ?_⟩
  intro x hx
  rcases lt_trichotomy (p x) P with hlt | he | hgt
  · have hle : sSup S ≤ (R - r x) / (P - p x) :=
      csSup_le ⟨0, h0⟩ (fun _ hu => hupper x hx hlt hu)
    rw [le_div_iff₀ (sub_pos.mpr hlt)] at hle
    linarith
  · simpa [he] using h.point hx he.le
  · have hle := le_csSup hb (show (r x - R) / (p x - P) ∈ S from
      Or.inr ⟨x, hx, hgt, rfl⟩)
    rw [div_le_iff₀ (sub_pos.mpr hgt)] at hle
    linarith

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Average the conditional winning probabilities on an arbitrary
probability space. There need not be any atoms. -/
theorem PairTransfer.average (h : PairTransfer G p r P R)
    (hg : ∀ᵐ x ∂μ, G x) (hp : Integrable p μ) (hr : Integrable r μ)
    (hP : ∫ x, p x ∂μ ≤ P) : ∫ x, r x ∂μ ≤ R := by
  have hc : Integrable (fun _ : Ω => P) μ := integrable_const _
  have hd : Integrable (fun _ : Ω => R) μ := integrable_const _
  by_cases hl : ∃ x, G x ∧ p x < P
  · obtain ⟨m, hm, he⟩ := h.affine hl
    have hdif : Integrable (fun x => p x - P) μ := hp.sub hc
    have hbound : ∫ x, r x ∂μ ≤ ∫ x, R + m * (p x - P) ∂μ :=
      integral_mono_ae hr (hd.add (hdif.const_mul m))
        (hg.mono fun x hx => he x hx)
    rw [integral_add hd (hdif.const_mul m), integral_const_mul,
      integral_sub hp hc] at hbound
    simp only [integral_const, probReal_univ, one_smul] at hbound
    exact hbound.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hm
      (sub_nonpos.mpr hP)))
  · have hle : (fun _ : Ω => P) ≤ᵐ[μ] p := hg.mono fun x hx =>
      le_of_not_gt (fun hh => hl ⟨x, hx, hh⟩)
    have he : (fun _ : Ω => P) =ᵐ[μ] p :=
      (integral_eq_iff_of_ae_le hc hp hle).mp
        (le_antisymm (integral_mono_ae hc hp hle) (by simpa using hP))
    have hbound := integral_mono_ae hr hd ((hg.and he).mono fun _ hx =>
      h.point hx.1 (le_of_eq hx.2.symm))
    simpa using hbound

end FalconQ64.Math.FullMixture
