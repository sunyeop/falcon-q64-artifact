/-
The exact displacement identity in sampling order, including the
effect of traversal rounding. The row norm is exactly the sum used
by CenterErrorProof, for the same stored widths and histories.
-/
import FalconQ64.Math.FullExpansionFactorInput

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Factor

open Matrix
open FalconQ64.Spec.Walk
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Math.CenterErrorProof (disp_split)
open FalconQ64.Math.IdealGeometry (idealCenters)

noncomputable section

variable {n L : ℕ} {f g F G : Poly n} {S : Tables} {t : Spec.Storage.ExpandedKey}

def ordered (L : ℕ) (x : ℕ → ℝ) : Row (L + 1) := fun i => x (visit (L + 1) i)

def fixed (S : Tables) (t : Spec.Storage.ExpandedKey) (tg : Target) (z : History) (j : ℕ) :=
  ((cFx S t tg z).getD j 0 : ℝ) / 2 ^ 64

def read (cs : List ℝ) (i : ℕ) := cs.getD i 0

theorem length_ordered (hn : n = 2 ^ (L + 1)) (ht : t.n = n) (x : ℕ → ℝ) :
    length (wordWidths t n L) (ordered L x) =
      Real.sqrt (∑ j ∈ Finset.range (2 * n), x j ^ 2 / storedSigma t j ^ 2) := by
  have hs (i : Slots (L + 1)) :
      wordWidths t n L i = storedSigma t (visit (L + 1) i) := by
    rw [wordWidths, widths_eq hn, storedSigma, ht]
    rfl
  unfold length
  simp only [hs, ordered, div_pow]
  rw [sum_visit (L + 1) (fun j => x j ^ 2 / storedSigma t j ^ 2),
    show 2 ^ (L + 1 + 1) = 2 * n by rw [hn, pow_succ']]

theorem Estimate.displacement (h : Estimate S t f g F G L) (tg : Target) (z : History) :
    residual L z (cStored S t tg z) ᵥ* wholeD S t f g F G L =
      ordered L (read (cStored S t tg z) - read (idealCenters f g F G tg z)) := by
  have he := Factor.displacement (ideal f g F G L) (stored S t n L) (input n L tg z)
  rw [residual_ideal h.size, residual_stored h.size S t h.degree] at he
  rw [wholeD, he]
  funext i
  simp only [residual, ordered, read, idealCenters, Pi.sub_apply]
  ring

/-- The standardized fixed-point residual is obtained by dividing
the first row on the right by wordWidths. -/
theorem Estimate.decomposition (h : Estimate S t f g F G L) (tg : Target) (z : History) :
    let e := ordered L ((fun j => (z j : ℝ)) - fixed S t tg z)
    let r := ordered L (fixed S t tg z - read (cStored S t tg z))
    let D := wholeD S t f g F G L
    ordered L (fixed S t tg z - read (idealCenters f g F G tg z)) = e ᵥ* D + r ᵥ* (1 + D) := by
  intro e r D
  have hs : input n L tg z ᵥ* (stored S t n L).U = e + r := by
    rw [residual_stored h.size S t h.degree]
    funext i
    simp only [e, r, ordered, read, residual, Pi.add_apply, Pi.sub_apply]
    ring
  have he := Factor.decomposition (ideal f g F G L) (stored S t n L) (input n L tg z) e r hs
  rw [residual_ideal h.size] at he
  refine Eq.trans ?_ he
  funext i
  simp only [e, ordered, read, idealCenters, residual, Pi.sub_apply]
  ring

/-- The coefficient is the full paper's xi, before any weakening
to the parameter used in the older upper-bound circuit. -/
theorem Estimate.stored_ideal_close (h : Estimate S t f g F G L) (tg : Target) (z : History) :
    Real.sqrt (∑ i ∈ Finset.range (2 * n),
      ((cStored S t tg z).getD i 0 - (idealCenters f g F G tg z).getD i 0) ^ 2 / storedSigma t i ^ 2) ≤
    ξ n * Real.sqrt (∑ i ∈ Finset.range (2 * n),
      ((z i : ℝ) - (cStored S t tg z).getD i 0) ^ 2 / storedSigma t i ^ 2) := by
  have hg := h.whole_gain (residual L z (cStored S t tg z))
  have he : residual L z (cStored S t tg z) = ordered L ((fun j => (z j : ℝ)) - read (cStored S t tg z)) :=
    rfl
  rw [h.displacement, he, length_ordered h.size h.degree, length_ordered h.size h.degree] at hg
  exact hg

theorem Estimate.fixed_ideal_close (h : Estimate S t f g F G L) (tg : Target) (z : History) :
    Real.sqrt (∑ i ∈ Finset.range (2 * n),
      (fixed S t tg z i - (idealCenters f g F G tg z).getD i 0) ^ 2 / storedSigma t i ^ 2) ≤
    ξ n * Real.sqrt (∑ i ∈ Finset.range (2 * n), stdResidual S t tg z i ^ 2) +
      (1 + ξ n) * Real.sqrt (∑ i ∈ Finset.range (2 * n),
        (fixed S t tg z i - (cStored S t tg z).getD i 0) ^ 2 / storedSigma t i ^ 2) := by
  have he := disp_split (2 * n) (fixed S t tg z) (read (cStored S t tg z))
    (read (idealCenters f g F G tg z)) (fun i => (z i : ℝ)) (storedSigma t)
    (ξ n) (ξ_nonneg n) (h.stored_ideal_close tg z)
  simp only [stdResidual, div_pow]
  exact he

end
end FalconQ64.Math.FullExpansion.Factor
