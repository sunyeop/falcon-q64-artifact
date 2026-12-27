/-
Theorem 3 by the D.5 and D.6 recurrences. The coefficients are
explicit functions of the degree and the step, calculated before
the choice of the target, the history or the expanded key.
-/
import FalconQ64.Math.FullExpansionLevelTable

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Spec.Walk
open FalconQ64.Spec.Storage (ExpandedKey)
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.WalkError
open FalconQ64.Cert.Online (tauR RotationClose uR)
open FalconQ64.Math.CenterError (centerDisp aTable bTable)

noncomputable section

variable {S : Tables} {t : ExpandedKey} {n k d p : ℕ} {f g F G : Poly n}
  {b : Bool} {res : ℕ → ℤ} {z : History} {x : WalkPoly ℤ}

def bValue (n : ℕ) := intercept n (leafLevel n)
def aValue (n : ℕ) := coeff n (leafLevel n)
def aSum (n : ℕ) := trace n (leafLevel n)

theorem majorant_values (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    0 < bValue n ∧ bValue n < bTable n ∧ (∀ i, 0 ≤ aValue n i) ∧
    (∑ i ∈ Finset.range (2*n), aValue n i) = aSum n ∧ 0 < aSum n ∧ aSum n < aTable n := by
  obtain ⟨⟨hb₀,hb⟩,ha⟩ := Bounds.table_sound n hn
  exact ⟨hb₀,hb,coeff_nonneg n (leafLevel n),coeff_sum n _ (by omega),ha⟩

theorem Context.majorant (h : Context S t f g F G) :
    0 < bValue n ∧ bValue n < bTable n ∧ (∀ i, 0 ≤ aValue n i) ∧
    (∑ i ∈ Finset.range (2*n), aValue n i) = aSum n ∧ 0 < aSum n ∧ aSum n < aTable n ∧
    ∀ tg z, centerDisp S t (Math.Walk.idealTreeOf f g F G) n tg z ≤ bValue n +
      ∑ i ∈ Finset.range (2*n), aValue n i * stdResidual S t tg z i ^ 2 := by
  obtain ⟨hb₀,hb,hc,hs,ha₀,ha⟩ := majorant_values n h.cert.key.deg
  exact ⟨hb₀,hb,hc,hs,ha₀,ha,h.all_histories⟩

/-- Same statement as CenterError.center_error_every_history, now by
the level proof with no dependence on the node circuit's coefficients. -/
theorem Context.theorem3 (h : Context S t f g F G) :
    ∃ (b : ℝ) (a : ℕ → ℝ), 0 ≤ b ∧ (∀ i, 0 ≤ a i) ∧ b ≤ bTable n ∧
      ∑ i ∈ Finset.range (2*n), a i ≤ aTable n ∧
      ∀ tg z, centerDisp S t (Math.Walk.idealTreeOf f g F G) n tg z ≤
        b + ∑ i ∈ Finset.range (2*n), a i * stdResidual S t tg z i ^ 2 := by
  obtain ⟨hb₀,hb,hc,hs,_,ha,hz⟩ := h.majorant
  exact ⟨bValue n, aValue n, hb₀.le, hc, hb.le, hs.trans_le ha.le, hz⟩

end

end FalconQ64.Math.FullExpansion.Level
