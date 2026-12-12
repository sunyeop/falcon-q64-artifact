/-
The two degrees (Falcon-512, Falcon-1024) and the admitted isigma words `(V₋, V₊)` of the
stored leaves, which the SamplerZAC leaf sampler and the key expansion use.
Rust: `scalar.rs` (`Degree`, `Degree::isigma_bounds`).
-/
import FalconQ64.Spec.Words

namespace FalconQ64.Spec

inductive Degree
  | n512
  | n1024
  deriving DecidableEq, Repr

/-- Smallest and largest admitted isigma word `(V₋, V₊)`.
Rust: `Degree::isigma_bounds` (scalar.rs). -/
def isigmaBounds : Degree → ℕ × ℕ
  | .n512 => (10545473239735499730, 14436202808370926194)
  | .n1024 => (10379392415608314711, 14208846822994440428)

end FalconQ64.Spec
