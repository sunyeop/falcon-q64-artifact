/-
The analytic weight bound is common to both precision choices.
Going from 84 bits to 80 bits drops at most 15 grid units after the
existing error of one unit. This gives exactly one 80-bit grid unit.
-/
import FalconQ64.Math.IndependentCellMass
import FalconQ64.Math.FullLeaf

set_option autoImplicit false

namespace FalconQ64.Math.IndependentCellApprox

open FalconQ64.Spec FalconQ64.Spec.IndependentGroup FalconQ64.Spec.PathDist
open FalconQ64.Math.DirectCellMass (centreOf Wz)
open FalconQ64.Math.DirectLeafMoment (cells leafSupport mem_cells leafSupport_eq
  m_notMem_cells CellApprox weightEps cellDensity)
open FalconQ64.Math.IndependentCellMass
open scoped ENNReal

theorem support (deg : Degree) (w C : ℕ) (hC : C < 2 ^ 64) (z : ℤ)
    (hz : z ∉ leafSupport (centreOf C)) :
    dens (K deg (w, C)) z = 0 := by
  by_contra hne
  have hs := (Math.dens_ne_zero_iff _ _).1 hne
  rw [K, PMF.support_map] at hs
  obtain ⟨x, -, rfl⟩ := hs
  exact hz (Finset.mem_Icc.2 (drawInput_range deg w C x hC))

theorem centre (deg : Degree) (w C : ℕ) (hC : C < 2 ^ 64) :
    dens (K deg (w, C)) (centreOf C) =
      1 - ∑ z ∈ cells (centreOf C), dens (K deg (w, C)) z := by
  have h : ∑ z ∈ leafSupport (centreOf C), dens (K deg (w, C)) z = 1 := by
    have hp := Math.dens_isProb (K deg (w, C))
    rw [← hp.tsum_one, tsum_eq_sum (s := leafSupport _) (fun z hz => support deg w C hC z hz)]
  rw [leafSupport_eq, Finset.sum_insert (m_notMem_cells _)] at h
  exact eq_sub_of_add_eq h

/-- Quantization from a certified 84-bit cutoff to the grid used by independent80. -/
theorem round80 {c v : ℝ} {z : ℤ} (W : ℕ)
    (h : CellApprox c v z ((W : ℝ) / 2 ^ 84)) :
    (1 - weightEps) * cellDensity c v z - 1 / 2 ^ 80 ≤ ((W / 16 : ℕ) : ℝ) / 2 ^ 80 ∧
      ((W / 16 : ℕ) : ℝ) / 2 ^ 80 ≤ (1 + weightEps) * cellDensity c v z := by
  have hlo : (W : ℝ) ≤ 16 * ((W / 16 : ℕ) : ℝ) + 15 := by
    exact_mod_cast (show W ≤ 16 * (W / 16) + 15 by omega)
  have hhi : 16 * ((W / 16 : ℕ) : ℝ) ≤ W := by
    exact_mod_cast (show 16 * (W / 16) ≤ W by omega)
  exact ⟨by linarith only [h.1, hlo], by linarith only [h.2, hhi]⟩

/-- Given the common endpoint facts, the 16-bit prefix and low word
implement a distribution on the 80-bit probability grid. -/
theorem distribution_of_endpoints (deg : Degree) (w C : ℕ) (hw : w < 2 ^ 64)
    (hC : C < 2 ^ 64) (hfit : DirectCellMass.EndpointFits deg w C)
    (happrox : ∀ z ∈ cells (centreOf C),
      CellApprox ((C : ℝ) / 2 ^ 64) ((w : ℝ) / 2 ^ 64) z ((Wz w C z : ℝ) / 2 ^ 84)) :
    FullLeaf.Distribution 80 ((C : ℝ) / 2 ^ 64) ((w : ℝ) / 2 ^ 64)
      (centreOf C) (dens (K deg (w, C))) where
  nonneg _ := ENNReal.toReal_nonneg
  support := support deg w C hC
  centre := centre deg w C hC
  approx z hz := by
    obtain ⟨h0, h1, h2⟩ := mem_cells.1 hz
    rw [mass deg w C hC hw hfit z h0 h1 h2]
    exact round80 (Wz w C z) (happrox z hz)

end FalconQ64.Math.IndependentCellApprox
