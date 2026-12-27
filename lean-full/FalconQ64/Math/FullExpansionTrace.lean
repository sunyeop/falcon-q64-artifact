/-
Appendix A.7. Arithmetic traces of the generator norm check. The exact
transform's indexing and final Fourier roots specify the mathematical
algorithm. Rounding constraints refer only to elementary operations.
-/
import FalconQ64.Math.FullExpansionDual

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Q32
noncomputable section

open FalconQ64.Spec.KeyDomain

variable {n m k : ℕ} {f g F G : Poly n}

def ForwardTrace (x X : ℕ → Vec m) (k : ℕ) : Prop :=
  X 0 = x 0 ∧ ∀ i < k, ∃ (ei eo : Perm m) (w t : Fin m → ℂ),
    (∀ j, ‖w j‖ = 1) ∧ (∀ j, ‖t j - w j‖ ≤ u) ∧
    x (i+1) ∘ eo = forward w (x i ∘ ei) ∧
    ForwardRound t (X i ∘ ei) (X (i+1) ∘ eo)

def InverseTrace (Y : ℕ → Vec m) (k : ℕ) : Prop :=
  ∀ i < k, ∃ (ei eo : Perm m) (w t : Fin m → ℂ),
    (∀ j, ‖w j‖ = 1) ∧ (∀ j, ‖t j - w j‖ ≤ u) ∧
    InverseRound t (Y i ∘ ei) (Y (i+1) ∘ eo)

theorem ForwardTrace.step {x X : ℕ → Vec m} (h : ForwardTrace x X k) (i : ℕ) (hi : i < k) :
    ForwardStep (x i) (x (i + 1)) (X i) (X (i + 1)) := by
  obtain ⟨ei, eo, w, t, hw, ht, hx, hy⟩ := h.2 i hi
  exact ⟨ei, eo, w, t, hw, ht, hx, hy.error⟩

theorem InverseTrace.step {Y : ℕ → Vec m} (h : InverseTrace Y k) (i : ℕ) (hi : i < k) :
    InverseStep (Y i) (Y (i + 1)) := by
  obtain ⟨ei, eo, w, t, hw, ht, hy⟩ := h i hi
  exact ⟨ei, eo, w, t, hw, ht, hy.error hw ht⟩

/-- A trace has no bound on the dual norm or on any global error. -/
structure Trace (f g : Poly n) where
  stages : ℕ
  count : 2 ^ stages = n / 2
  x : ℕ → Vec (n / 2)
  X : ℕ → Vec (n / 2)
  Y : ℕ → Vec (n / 2)
  D : Fin (n / 2) → ℝ
  S : Fin (n / 2) × Bool → ℝ
  forward : ForwardTrace x X stages
  fourier : Fourier f g (x stages)
  denom : Denominator (X stages) D
  dual : RoundedDual (X stages) (Y 0) D
  inverse : InverseTrace Y stages
  sum : ∀ p, Squares (Y stages p) (S p)

namespace Trace

variable (t : Trace f g) (h : Initial f g F G)

def Accepts (cut : ℕ) : Prop := ∑ p, t.S p ≤ cut * u

include h in
theorem stage_bound : t.stages ≤ 9 := by
  have h1 : 2 ^ t.stages ≤ (2 : ℕ) ^ 9 := by rw [t.count]; have := h.deg; omega
  exact (pow_le_pow_iff_right₀ (by norm_num : 1 < (2 : ℕ))).mp h1

include h in
theorem sqrt_bound : 1 ≤ Real.sqrt (n / 2 : ℕ) := by
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  simpa using (show 1 ≤ ((n / 2 : ℕ) : ℝ) by exact_mod_cast (show 1 ≤ n / 2 by have := h.deg; omega))

include h in
theorem error : length (t.X t.stages - t.x t.stages) ≤ E := by
  have hm : n / 2 ≤ 512 := by have := h.deg; omega
  have hk := t.stage_bound h
  have h0 := forward_gain t.forward.step
  have h1 : (2 : ℝ) ^ t.stages = (n / 2 : ℕ) := by exact_mod_cast t.count
  rw [h1, t.fourier.length_eq] at h0
  have h2 : length (t.x 0) ≤ 130 := by
    apply (mul_le_mul_iff_right₀ (lt_of_lt_of_le (by norm_num) (sqrt_bound h))).mp
    rw [← h0]
    exact h.firstNorm
  exact (forward_error hm hk h2 t.forward.1 t.forward.step).le

include h in
theorem forward_length : length (t.X t.stages) ≤ Real.sqrt (n / 2 : ℕ) * 130 + E := by
  have ha := h.firstNorm
  rw [← t.fourier.length_eq] at ha
  linarith [length_sub (t.X t.stages) (t.x t.stages), t.error h]

include h in
theorem ideal_length :
    Real.sqrt (Tmean n f g) ≤
      (1 + c (n / 2) * Real.sqrt (Tmean n f g)) *
        (length (t.Y 0) / Real.sqrt (n / 2 : ℕ) + a) ∧
    length (t.Y 0) / Real.sqrt (n / 2 : ℕ) ≤
      4097 / 4096 * Real.sqrt (Tmean n f g) + a := by
  have hm := sqrt_bound h
  have hm' : 0 < Real.sqrt (n / 2 : ℕ) := by linarith
  have hb := h.dual_bounds t.fourier (t.error h) t.denom
  have hr := t.dual.error hm (t.forward_length h)
  have hc : 0 ≤ 1 + c (n / 2) * Real.sqrt (Tmean n f g) := by
    unfold c
    have := E_pos
    positivity
  have hr' : length (Q32.dual (t.X t.stages) t.D - t.Y 0) ≤ Real.sqrt (n / 2 : ℕ) * a := by
    simpa only [length, Pi.sub_apply, norm_sub_rev (t.Y 0 _) (Q32.dual _ _ _)] using hr
  have h0 := length_sub (Q32.dual (t.X t.stages) t.D) (t.Y 0)
  have h1 := length_sub (t.Y 0) (Q32.dual (t.X t.stages) t.D)
  constructor
  · apply (mul_le_mul_iff_right₀ hm').mp
    apply hb.1.trans
    rw [← mul_assoc, mul_comm (Real.sqrt _), mul_assoc, mul_add (Real.sqrt _), mul_div_cancel₀ _ hm'.ne']
    exact mul_le_mul_of_nonneg_left (by linarith) hc
  · rw [div_le_iff₀ hm']
    linarith [hb.2]

include h in
theorem measured_bounds :
    (1 - 10 * u) * (length (t.Y 0) / Real.sqrt (n / 2 : ℕ)) - 552 * u ≤ length (t.Y t.stages) ∧
    length (t.Y t.stages) ≤ (1 + 10 * u) * (length (t.Y 0) / Real.sqrt (n / 2 : ℕ)) + 552 * u :=
  inverse_gain (by have := h.deg; omega) (t.stage_bound h) t.count t.inverse.step

theorem floor_sum :
    length (t.Y t.stages) ^ 2 - 2 * (((n / 2 : ℕ) : ℝ) * 2) * u ≤ ∑ p, t.S p ∧
    ∑ p, t.S p ≤ length (t.Y t.stages) ^ 2 := by
  rw [length_sq]
  constructor
  · have hh := Finset.sum_le_sum (s := Finset.univ) (fun p _ => (t.sum p).error.1)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hh
    push_cast at hh
    linarith
  · exact Finset.sum_le_sum fun p _ => (t.sum p).error.2

end Trace

end
end FalconQ64.Math.FullExpansion.Q32
