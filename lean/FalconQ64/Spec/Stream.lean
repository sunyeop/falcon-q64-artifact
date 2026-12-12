/-
The probability model of the byte stream: a stream of `n` independent uniform bytes is the PMF
`streamDist n` on lists of length `n` (first byte read first), defined by the obvious recursion. The
SamplerZAC signer reads the salt and the 376-byte sampler blocks of an attempt from its pseudorandom
stream, which is modeled as such a stream (`Math.DirectCandidate`).

Paper: `construction.tex` (an independent uniform salt and sampler bytes for each attempt).
Rust: none (probability model; the Rust signer reads SHAKE output, related to the stream by the
SHAKE model hypothesis of the Rust-level statements).
-/
import FalconQ64.Spec.Degree
import Mathlib.Probability.ProbabilityMassFunction.Constructions

namespace FalconQ64.Spec
open scoped ENNReal

/-- One uniform byte `0 ≤ b < 256`. -/
noncomputable def byteDist : PMF ℕ :=
  (PMF.ofFintype (fun _ : Fin 256 => (256 : ℝ≥0∞)⁻¹)
    (by simp [Finset.card_univ, ENNReal.mul_inv_cancel])).map Fin.val

/-- `n` independent uniform bytes, as a list; the head is read first. -/
noncomputable def streamDist : ℕ → PMF (List ℕ)
  | 0 => PMF.pure []
  | n + 1 => byteDist.bind fun a => (streamDist n).map (a :: ·)

end FalconQ64.Spec
