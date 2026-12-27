/-
Full paper, Appendix C.  Only the grid spacing in the final floor changes
between the independent and the reserve-available leaf distributions.
-/
import FalconQ64.Math.DirectLeafMoment
import FalconQ64.Spec.Degree

set_option autoImplicit false

namespace FalconQ64.Math.FullLeaf

open DirectLeafMoment FalconQ64.Spec

/-- Integer orders in Proposition 2 of the full paper. -/
def betaN : Degree → ℕ
  | .n512 => 2680
  | .n1024 => 3840

theorem betaN_two (deg : Degree) : 2 ≤ betaN deg := by cases deg <;> decide

/-- Per-draw divergence limit for independent inputs, in nats. -/
noncomputable def delta (deg : Degree) : ℝ :=
  (match deg with | .n512 => 9 | .n1024 => 8) / 2 ^ 81

/-- A rounded leaf law on the grid with spacing `2^(-bits)`.
The reference density used in `approx` precedes the discrete normalization. -/
structure Distribution (bits : ℕ) (c v : ℝ) (m : ℤ) (q : ℤ → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ q z
  support : ∀ z, z ∉ leafSupport m → q z = 0
  centre : q m = 1 - ∑ z ∈ cells m, q z
  approx : ∀ z ∈ cells m, (1 - weightEps) * cellDensity c v z - 1 / 2 ^ bits ≤ q z ∧
    q z ≤ (1 + weightEps) * cellDensity c v z

theorem distribution84_iff {c v : ℝ} {m : ℤ} {q : ℤ → ℝ} :
    Distribution 84 c v m q ↔ LeafDist c v m q :=
  ⟨fun h => ⟨h.nonneg, h.support, h.centre, h.approx⟩,
   fun h => ⟨h.nonneg, h.support, h.centre, h.approx⟩⟩

theorem Distribution.neg {bits : ℕ} {c v : ℝ} {m : ℤ} {q : ℤ → ℝ}
    (hq : Distribution bits c v m q) :
    Distribution bits (-c) v (-m) (fun z => q (-z)) where
  nonneg z := hq.nonneg _
  support z hz := hq.support _ (by simp only [leafSupport, Finset.mem_Icc] at hz ⊢; omega)
  centre := by
    simp only [neg_neg]
    rw [hq.centre, sum_cells_neg m q]
  approx z hz := by
    have hz' : -z ∈ cells m := by simp only [mem_cells] at hz ⊢; omega
    have e := cellDensity_neg c v (-z)
    rw [neg_neg] at e
    rw [e]
    exact hq.approx _ hz'

end FalconQ64.Math.FullLeaf
