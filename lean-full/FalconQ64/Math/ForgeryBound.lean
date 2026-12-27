/-
Here the earlier experiment counts individual attempts. The full
experiment uses the same ideal exponent limits and counts calls,
as in `Refine/FullStatement.lean`.

The environment data of the forgery bound for the SamplerZAC signer (`distribution.tex`
`thm:main`, Table `tab:direct-loss`): a returned key with its signer setup (`ReturnedKey`) and the
upper limit `lamTable n` on the ideal security level (`128` / `256`).

Model (used by `Math.DirectTransfer.direct_forgery_transfer` and `Refine.Theorem5Direct`): the
environment `ω` (key and adversary coins) has any distribution `μ`; every `ω` carries a returned key
(`ReturnedKey`: `SignerSetup`, both layouts) and the adversary's request rule; the forgery event
is a set of pairs (environment, observed transcript). The ideal bound is a hypothesis: the project
does not prove ideal security. No Rust function.
-/
import FalconQ64.Math.Theorem5
import FalconQ64.Math.EventTransfer

set_option autoImplicit false

namespace FalconQ64.Math.ForgeryBound

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Math.CandidateDist FalconQ64.Math.Theorem5 FalconQ64.Math.Adaptive FalconQ64.Spec.SignAttempt

/-- A key returned by the expansion (either layout), with everything the signing theorems
assume (`SignerSetup`). -/
structure ReturnedKey (n : ℕ) where
  xof : Spec.Expand.Xof
  tabs : Spec.Expand.Tables
  Pw : ℕ → ℤ
  S : Spec.Walk.Tables
  compact : Bool
  raw : List ℕ
  f : Poly n
  g : Poly n
  F : Poly n
  G : Poly n
  h : Fin n → ℕ
  t : Storage.ExpandedKey
  setup : SignerSetup xof tabs Pw S compact raw f g F G h t

/-- Maximum exponent `λ` for the ideal forgery bound `2^-λ`.
The full paper allows all `λ` from zero to this value. -/
def lamTable (n : ℕ) : ℝ := if n = 512 then 128 else 256

end FalconQ64.Math.ForgeryBound
