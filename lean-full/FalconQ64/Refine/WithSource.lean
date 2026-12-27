/-
Extract a one-parameter family from the elaborated Rust signing code.
Only the initializer of the attempt stream is abstracted. Each wrapper
is obtained by changing its single call to the preceding definition.
The kernel checks the generated definitions and the specialization
equalities below. The Charon/Aeneas source files remain untouched.
-/
import FalconQ64.Generated.Funs
import Lean

set_option autoImplicit false

namespace FalconQ64.Refine.WithSource

open Lean Elab Command Meta

private def liftBody (original redirected generated : Name) (through : Option Name) :
    CommandElabM Unit := do
  let .defnInfo src ← getConstInfo original | throwError "{original} is not a definition"
  unless src.levelParams.isEmpty do throwError "Expected monomorphic code at {original}"
  let sourceTy := (← getConstInfo ``falcon_scalar.signing.pseudorandom_stream).type
  let value ← liftTermElabM do
    withLocalDeclD `source sourceTy fun source => do
      let repl := match through with
        | some f => mkApp (mkConst f) source
        | none => source
      unless src.value.getUsedConstants.contains redirected do
        throwError "{original} does not call {redirected}"
      let term := src.value.replace fun e =>
        if e.isConstOf redirected then some repl else none
      if term.getUsedConstants.contains redirected then
        throwError "Failed to abstract {redirected} in {original}"
      mkLambdaFVars #[source] term
  let type := mkForall `source .default sourceTy src.type
  liftTermElabM do
    addDecl <| .defnDecl {src with «name» := generated, value, type, all := [generated]}

/-- The actual call chain in both extracted profiles. -/
def chain : List Name :=
  [``falcon_scalar.signing.sample_attempt,
   ``falcon_scalar.signing.attempt_loop_loop.body,
   ``falcon_scalar.signing.attempt_loop_loop,
   ``falcon_scalar.signing.attempt_loop,
   ``falcon_scalar.signing.SigningKey.sign_buffers,
   ``falcon_scalar.signing.SigningKey.sign_in_domain,
   ``falcon_scalar.signing.SigningKey.sign_into,
   ``falcon_scalar.signing.SigningKey.sign,
   ``falcon_scalar.signing.sign_prepared]

run_cmd do
  let mut redirect := ``falcon_scalar.signing.pseudorandom_stream
  let mut through := none
  for f in chain do
    let generated := Name.str `FalconQ64.Refine.WithSource f.getString!
    liftBody f redirect generated through
    redirect := f
    through := some generated

open Aeneas Aeneas.Std Result falcon_scalar

abbrev Source :=
  Std.Array Std.U8 40#usize → Std.U64 → Slice Std.U8 →
    Result (shake.Shake256Reader × Slice Std.U8)

theorem sample_attempt_original :
    sample_attempt signing.pseudorandom_stream = signing.sample_attempt := rfl

theorem loop_body_original :
    body signing.pseudorandom_stream = signing.attempt_loop_loop.body := rfl

theorem attempt_loop_loop_original :
    attempt_loop_loop signing.pseudorandom_stream = signing.attempt_loop_loop := rfl

theorem attempt_loop_original :
    attempt_loop signing.pseudorandom_stream = signing.attempt_loop := rfl

theorem sign_buffers_original :
    sign_buffers signing.pseudorandom_stream = signing.SigningKey.sign_buffers := rfl

theorem sign_in_domain_original :
    sign_in_domain signing.pseudorandom_stream = signing.SigningKey.sign_in_domain := rfl

theorem sign_into_original :
    sign_into signing.pseudorandom_stream = signing.SigningKey.sign_into := rfl

theorem sign_original :
    sign signing.pseudorandom_stream = signing.SigningKey.sign := rfl

theorem sign_prepared_original :
    sign_prepared signing.pseudorandom_stream = signing.sign_prepared := rfl

end FalconQ64.Refine.WithSource
