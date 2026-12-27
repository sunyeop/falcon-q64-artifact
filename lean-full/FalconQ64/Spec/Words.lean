/-
The word modulus `H = 2^64` of the fixed-point words.
Paper: `primitive.tex` §`sec:point-primitives`, `construction.tex` (fixed-point words).

Everything here is a definition over `ℕ` and `ℤ`. Nothing imports the code
extracted from Rust.
-/
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic

namespace FalconQ64.Spec

/-- The word modulus `H = 2^64`; a word `w` stands for the real `w / H`. -/
def H : ℕ := 2 ^ 64

end FalconQ64.Spec
