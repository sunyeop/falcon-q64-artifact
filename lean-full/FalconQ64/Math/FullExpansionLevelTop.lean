/-
Final D.6 inequalities, now with the three actual level passes.
They apply to every target and integer history. No range condition is
needed for these comparisons of the virtual arithmetic.
-/
import FalconQ64.Math.FullExpansionLevelRuns

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Spec.Walk
open FalconQ64.Spec.Storage (ExpandedKey)
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.WalkError
open FalconQ64.Cert.Online (tauR RotationClose uR)
open FalconQ64.Math.FullExpansion.Factor (fixedWalk residualNorm rightError leftError resultError
  ξ ξ_nonneg second shiftBound topBound Φ₂)

noncomputable section

variable {S : Tables} {t : ExpandedKey} {n k d p : ℕ} {f g F G : Poly n}
  {b : Bool} {res : ℕ → ℤ} {z : History} {x : WalkPoly ℤ}

theorem Context.top_input (h : Context S t f g F G) (tg : Target) (z : History) :
    wnorm n (fixedWalk S t n tg z).leftIn ≤ leftT n (leafLevel n) 1 (residualNorm S t n tg z 0) :=
  (h.cert.on_top tg z).1.trans (h.input_bound tg z)

theorem Context.left_error (h : Context S t f g F G) (tg : Target) (z : History) :
    leftError S t n (leafLevel n) tg z ≤
      (left n (leafLevel n) 1 (residualNorm S t n tg z 0) (residualNorm S t n tg z n) (leafLevel n)).ρ := by
  have hp := (h.left_pass tg z).ρ _ le_rfl
  rw [h.left_top] at hp
  exact hp

theorem Context.phi (h : Context S t f g F G) (tg : Target) (z : History) :
    let R := residualNorm S t n tg z 0
    let L := residualNorm S t n tg z n
    rightError S t n tg z ≤ phi1 n (leafLevel n) 1 R L ∧
      Φ₂ S t n (leafLevel n) tg z ≤ phi2 n (leafLevel n) 1 R L := by
  obtain ⟨hv,hr⟩ := h.right_errors tg z
  refine ⟨hr, ?_⟩
  rw [Φ₂, phi2, Level.gain, mul_one, show width (leafLevel n) = n from h.cert.factors.size.symm]
  exact add_le_add (add_le_add (h.left_error tg z)
    (mul_le_mul_of_nonneg_left hv (second_pos _).le)) le_rfl

theorem Context.phi_nonneg (h : Context S t f g F G) (tg : Target) (z : History) :
    0 ≤ rightError S t n tg z ∧ 0 ≤ Φ₂ S t n (leafLevel n) tg z := by
  have hg : 0 ≤ shiftBound n n := by
    have hr := Level.gain_nonneg n (leafLevel n)
    rwa [Level.gain, show width (leafLevel n) = n from h.cert.factors.size.symm] at hr
  exact ⟨Real.sqrt_nonneg _, add_nonneg (add_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (second_pos _).le (wnormR_nonneg ..)))
    (mul_nonneg (mul_nonneg (by norm_num) unit_pos.le) hg)⟩

theorem Context.top (h : Context S t f g F G) (tg : Target) (z : History) :
    Real.sqrt (CenterError.centerDisp S t (Math.Walk.idealTreeOf f g F G) n tg z) ≤
      total n (leafLevel n) (residualNorm S t n tg z 0) (residualNorm S t n tg z n) := by
  obtain ⟨h1,h2⟩ := h.phi tg z
  obtain ⟨hr,hl⟩ := h.phi_nonneg tg z
  exact (h.cert.on_top tg z).2.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (pair_mono hr hl h1 h2) (add_nonneg zero_le_one (ξ_nonneg n))))

end

end FalconQ64.Math.FullExpansion.Level
