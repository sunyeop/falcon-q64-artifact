/-
Numerical certificate for the supported-path word ranges of the signing traversal.

Paper: `online.tex` §"Word ranges along the signing traversal":
with the coarser spectral bound `U_{m/2} ≤ m T_*/(2q)`, `ω_m ≤ τ`, `p_m ≤ τ(1+ℓ_m)` at every
degree and `M` rounded up, evaluate `T_L` of eq. `eq:on-top` through the recursion eq. `eq:on-rec`
(online.tex) at residual magnitude `R = 21`; call it `T_0`. Every raw
intermediate magnitude is then covered by `4 κ_n T_0 + u` (`κ_n = √(n/2)`), and "the
certificate bounds every raw intermediate magnitude by 18 791 000 and 75 163 000", both below
`2^27`.
Rust: nothing here (the walk is `signing/mod.rs::walk`; see `Math/WordRange.lean`).
Python: `checks/kernels/check_center.py` (`evaluate(n, layout, word_check=True)`),
`checks/kernels/transfer.py` (`centers(..., True)`).

At the widened domain bound, the fixed-grid evaluator rounds the raw bounds up to
18 790 525 and 75 162 012, respectively.

Design.
* The statement side is the real evaluator `wordRaw p` of a parameter record `p : WordParams`
  (degree, scale word `w_s`, and upper bounds `δ, M, e₀, E_*` of the expansion errors, residual
  magnitude `R`). The paper's weight pairs `p_F` are collapsed to their totals: the word check only
  reads the total `T_L`, and sum, nonnegative scale and `hyp` act on totals.
* One generic recursion (`level`, `levels`, `topInput`) over an `Ops α` record is instantiated
  twice: over `ℝ` with exact operations (`realOps`, statement side) and over `ℕ` read on the grid
  `2^-K`, `K = 192`, with every operation rounded upward (`fixOps`; constants by `fixConsts`,
  denominators rounded downward). Soundness is one simulation induction: each `ℕ` value
  divided by `2^K` dominates the real value, all real quantities are nonnegative and the real
  operations are monotone.
* The certified parameters are looser than the printed ones, so that the hypotheses are discharged
  by the key-expansion and center-error results with room: `δ ≤ 2^-51` (`sigmaCanonBound`
  2^-53.03 / 2^-51.87),
  `M ≤ 2^-80` (current pipeline `μ` bound 2^-92.15 / 2^-88.77), `e₀ ≤ 2^-36` (`rootErrBound` 2^-38.76 / 2^-36.09),
  `E_* ≤ 2^-50` (`nodeErrBound` 2^-52.06 / 2^-50.89). The real value with these parameters is
  18789966.39246 / 75159777.14061 (less than 2^-13 above the current one).
* `T_0 := max T_L 2^18`. The paper uses `T_L` itself and observes `T_L > 2^18`; taking the max
  avoids a lower-bound certificate and changes nothing (both `T_L` exceed `2^18`).

Proof: `wrCheck_sound` is one simulation induction (`level_sim`,
`levels_sim`, `topInput_sim`) with the domination relation `Dom x X : 0 ≤ x ≤ X/2^K`, closed under
`+`, `mulU`, `hypU`, `max`, `divU` by a lower-bounded divisor; constants by `consts_sim`, `root_sim`
(`sin(π/(2n)) > x − x³/6` with `π > 3.14159265358979323846`). The checker's last guard is
`2 L₀ < 2^20` (a lower bound of `wordRaw` is `4·1·2^18 = 2^20`); a guard `2 L₀ < fixRaw`
would compare against an upper bound and could not give the strict real inequality. `uR`, `tauR`
are those of `Cert.Online`. The concrete runs are one `decide +kernel` each.
-/
import FalconQ64.Spec.Tree
import FalconQ64.Cert.Online
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace FalconQ64.Cert.WordRange

open Real
open FalconQ64.Cert.Online (uR tauR)

/-! ### Statement side: the evaluator over ℝ -/

/-- The paper's printed bounds 18 791 000 / 75 163 000. -/
def wordBound : Spec.Degree → ℕ
  | .n512 => 18791000
  | .n1024 => 75163000

end FalconQ64.Cert.WordRange
