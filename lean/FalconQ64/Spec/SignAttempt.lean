/-
A signing target and the common output map of a candidate (`candidateMap`). Spec only
(no Math, no Generated); the signer's attempt `Spec.DirectSigner.directStreamAttempt` uses it.

Paper: `signing.tex` Algorithm `alg:sign` (the `Traverse` step, the range-check failure, line
`ln:retry`, encoding); `center_error.tex` (the virtual traversal agrees with the implementation up
to the first failed range check; the common output map records that failure).
Rust: `signing/mod.rs` `sample_candidate` (`sample_pair`, `reconstruct_candidate`, gates, encode).
-/
import FalconQ64.Spec.Walk
import FalconQ64.Spec.Output
import FalconQ64.Spec.SignLoop

set_option autoImplicit false

namespace FalconQ64.Spec.SignAttempt

open FalconQ64.Spec FalconQ64.Spec.Walk
open FalconQ64.Spec.Output (CandidateOutcome candidateOutcome)

/-- The data of a signing target: the inputs of the output map (salt, hashed target words,
the two centered center words `cf`, `ncf`); the traversal residues are `SignTarget.tg`
(there is no separate `tg` field). -/
structure SignTarget where
  salt : List ℕ
  target : List ℤ
  cf : List ℤ
  ncf : List ℤ

/-- The centered residues driven by the code: `a₀ = ncf`, `a₁ = cf` (as the code reads them, `Spec/DirectCode.lean`). -/
def SignTarget.tg (st : SignTarget) : Target :=
  ⟨fun j => st.ncf.getD j 0, fun j => st.cf.getD j 0⟩

/-- Some visited leaf fails the integer-part range check (`Spec.Walk.intRangeOk`, Rust
`checked_integer`). -/
def rangeFails (vs : List (Visit ℤ)) : Bool := vs.any fun v => !decide (intRangeOk (v.center / 2 ^ 64))

/-- The common output map of a candidate (all three experiments): the virtual traversal on the
history `zs` decides the failure symbol; otherwise reconstruction, gates and encoding of
`Spec.Output.candidateOutcome` on the coefficient vectors `histVec`. -/
def candidateMap (S : Tables) (t : Storage.ExpandedKey) (st : SignTarget) (zs : List ℤ) :
    CandidateOutcome :=
  candidateOutcome t st.salt st.target st.cf st.ncf
    (if rangeFails ((walk (fxArith S t) t.n st.tg (fun i => zs.getD i 0)).visits t.n) then none
     else some (List.ofFn (histVec t.n zs).1, List.ofFn (histVec t.n zs).2))

end FalconQ64.Spec.SignAttempt
