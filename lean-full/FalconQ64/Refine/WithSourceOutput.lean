/-
The signing wrapper and output encoder use the same proofs for every
stream initializer. The attempt is definitionally the continuation used
in the per-attempt probability proof.
-/
import FalconQ64.Refine.WithSourceTrace
import FalconQ64.Refine.DirectOutput

set_option autoImplicit false

namespace FalconQ64.Refine.WithSource

open Aeneas Aeneas.Std Result falcon_scalar

run_cmd reuseWrapper ``FalconQ64.Refine.DirectOutput.sign_buffers_spec
run_cmd reuseWrapper ``FalconQ64.Refine.DirectOutput.sid_triple

theorem sample_attempt_eq (src : Source) (key : signing.SigningKey)
    (mu : Std.Array Std.U8 64#usize) (hedged : Std.Array Std.U8 40#usize)
    (a : Std.U64) (b : signing.AttemptBuffers) :
    sample_attempt src key mu hedged a b =
      DirectOutput.sampleAttemptWithStream key mu b (src hedged a b.salt) := rfl

/-- An entire independent supply for one public call. A default is needed
only to type the function on malformed rows. For full-length rows no
64-bit counter can ever reach the default. -/
noncomputable def fromRow (read : List ℕ → shake.Shake256Reader) (row : List (List ℕ)) : Source :=
  fun _ a salt => shake.Shake256Reader.read (read (row[a.val]?.getD [])) salt

theorem fromRow_at (read : List ℕ → shake.Shake256Reader) (row : List (List ℕ))
    (hedged : Std.Array Std.U8 40#usize) (a : Std.U64) (salt : Slice Std.U8)
    (z : List ℕ) (hz : row[a.val]? = some z) :
    fromRow read row hedged a salt = shake.Shake256Reader.read (read z) salt := by
  simp [fromRow, hz]

end FalconQ64.Refine.WithSource
