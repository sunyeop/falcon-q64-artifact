/-
External SHAKE assumptions and output-buffer semantics of both extracted signers.
These definitions place no restrictions on the leaf implementation.
-/
import FalconQ64.Spec.DirectCodeCommon
import FalconQ64.Spec.Expand

set_option autoImplicit false

namespace FalconQ64.Spec.DirectSigner

open Aeneas Aeneas.Std Result
open falcon_scalar

/-! ### The SHAKE hypotheses -/

/-- The SHAKE hypothesis of the signer: `signing::xof(parts)` returns a reader that delivers the
stream `X` of the concatenated parts. -/
def XofStreams (X : List ℕ → ℕ → ℕ) : Prop :=
  ∀ parts : Slice (Slice Std.U8), ∃ r, signing.xof parts = ok r ∧
    ∀ k, Streams k r (X (parts.val.flatMap fun p => bytesOf p.val))

/-- The SHAKE hypothesis of key preparation: `preparation::shake::<N>(data)` returns the first
`N` bytes of `xof data`. -/
def ShakeRefines (xof : Expand.Xof) : Prop :=
  ∀ (N : Std.Usize) (data : Slice Std.U8),
    ∃ out : Std.Array Std.U8 N, preparation.shake N data = ok out ∧
      bytesOf out.val = xof (bytesOf data.val) N.val

/-- The SHAKE hypothesis on `Shake256Reader::clear` (opaque in the extraction): it returns. The
cleared reader is not read again (`sample_attempt` drops it). -/
def ClearOk : Prop := ∀ r : shake.Shake256Reader, ∃ r', shake.Shake256Reader.clear r = ok r'

/-! ### Call outputs -/

/-- The signature area `out[..len]` after a call: on a signature `sig` the call returns
`Some(len)` and the area holds `sig`; on a failure it returns `None` and the area is zero. The
bytes after the area are not written. -/
def callOut (len : ℕ) (expected : Option (List ℕ)) (r : Option Std.Usize) (out out' : List ℕ) : Prop :=
  out'.drop len = out.drop len ∧
  match expected with
  | some sig => r.map (·.val) = some len ∧ out'.take len = sig
  | none => r = none ∧ out'.take len = List.replicate len 0

end FalconQ64.Spec.DirectSigner
