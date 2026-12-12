/-
The printed inputs of the certified Theorem-4 evaluation in the terms of
`Math/CandidateDist.lean`. Imports `Cert.Budget`, so that `Math/CandidateDist.lean` does not
rebuild the kernel certificates; `Cert.CommonTail` and `Cert.DirectTreeBound` use these numbers.

Paper: `composition.tex` (constants and evaluation).

Contents: the degree of a key size (`degOf_512`, `degOf_1024`, `degreeN_degOf`) and the printed
rationals `b, A, δ', e'` of `Cert.Budget` as reals (`certB`, `certA`, `certDelta`, `certE`) with the
derived `ε = 2δ' + δ'²` (`certEps`).
-/
import FalconQ64.Math.CandidateDist
import FalconQ64.Cert.Budget
import FalconQ64.Spec.Degree
import FalconQ64.Spec.Stream
import FalconQ64.Cert.ExpPoly
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import FalconQ64.Math.Ln2
import FalconQ64.Math.LogBound
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Group.Nat.Even
import FalconQ64.Math.DiscreteGaussian
import FalconQ64.Spec.Output
import FalconQ64.Math.StreamDist
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import FalconQ64.Math.GaussianNormalizer
import FalconQ64.Math.EventTransfer
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false

namespace FalconQ64.Math.CandidateDist

open FalconQ64.Spec FalconQ64.Spec.PathDist FalconQ64.Math.Adaptive
open FalconQ64.Spec.Output (degreeN)

/-! ### Degrees -/

theorem degOf_512 : degOf 512 = .n512 := by
  unfold degOf KeyDomain.logn Storage.degreeOf
  rw [show (512 : ℕ) = 2 ^ 9 by norm_num, Nat.log2_two_pow]
  rfl

theorem degOf_1024 : degOf 1024 = .n1024 := by
  unfold degOf KeyDomain.logn Storage.degreeOf
  rw [show (1024 : ℕ) = 2 ^ 10 by norm_num, Nat.log2_two_pow]
  rfl

theorem degreeN_degOf (n : ℕ) (hn : n = 512 ∨ n = 1024) : degreeN (degOf n) = n := by
  rcases hn with rfl | rfl
  · rw [degOf_512]; rfl
  · rw [degOf_1024]; rfl

/-! ### Theorem `thm:adaptive-moment`'s constants from the printed rationals -/

/-- The printed inputs `b, A, δ', e'` (least multiples of `2^-256` above the printed values) and
the derived `ε = 2δ'+δ'²` (`composition.tex`). -/
noncomputable def certB (dg : Degree) : ℝ := (Cert.Budget.bNumOf dg : ℝ) / 2 ^ 256
noncomputable def certA (dg : Degree) : ℝ := (Cert.Budget.aNumOf dg : ℝ) / 2 ^ 256
noncomputable def certDelta (dg : Degree) : ℝ := (Cert.Budget.dNumOf dg : ℝ) / 2 ^ 256
noncomputable def certE : ℝ := (Cert.Budget.eNum : ℝ) / 2 ^ 256
noncomputable def certEps (dg : Degree) : ℝ := 2 * certDelta dg + certDelta dg ^ 2

end FalconQ64.Math.CandidateDist
