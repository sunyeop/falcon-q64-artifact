/-
The logarithm bound `-log(1-J) ≤ J/(1-J)` for `J < 1` (`neg_log_one_sub_le`), used by
`Cert.Budget.ell_le` for `ℓ = −log(1−e) ≤ e/(1−e)` (`composition.tex`).
No Rust function (pure math).
-/
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace FalconQ64.Math

open Finset

/-- `-log(1-J) ≤ J/(1-J)` for `J < 1`. -/
theorem neg_log_one_sub_le {J : ℝ} (hJ : J < 1) :
    -Real.log (1 - J) ≤ J / (1 - J) := by
  have hx : 0 < 1 - J := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  have e : J / (1 - J) = (1 - J)⁻¹ - 1 := by
    field_simp [hx.ne']
    ring
  linarith

end FalconQ64.Math
