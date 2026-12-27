/-
Reuse the kernel terms of the source-independent signing wrappers.
Replace the signing calls in a conditional theorem by the corresponding
WithSource functions. The kernel must accept the resulting proof for an
arbitrary stream source. The signing result is not a premise of the final
application. Only the local contract of the next function is required.
-/
import FalconQ64.Refine.WithSource
import FalconQ64.Refine.SignEntry

set_option autoImplicit false

namespace FalconQ64.Refine.WithSource

open Lean Elab Command Meta

def reuseWrapper (original : Name) : CommandElabM Unit := do
  let kernel := (← getEnv).checked.get
  let some (.thmInfo thm) := kernel.find? original | throwError "Missing theorem {original}"
  let sourceTy := (← getConstInfo ``falcon_scalar.signing.pseudorandom_stream).type
  let dst := Name.str `FalconQ64.Refine.WithSource original.getString!
  let (ty, pf) ← liftTermElabM do
    withLocalDeclD `source sourceTy fun source => do
      let abstractCalls (term : Expr) := term.replace fun e =>
        if let .const f _ := e then
          if chain.contains f then
            some (mkApp (mkConst (Name.str `FalconQ64.Refine.WithSource f.getString!)) source)
          else none
        else none
      let ty ← mkForallFVars #[source] (abstractCalls thm.type)
      let pf ← mkLambdaFVars #[source] (abstractCalls thm.value)
      return (ty, pf)
  liftTermElabM do
    addDecl <| .thmDecl {thm with «name» := dst, type := ty, value := pf, all := [dst]}

run_cmd reuseWrapper ``FalconQ64.Refine.SignEntry.sign_into_eq
run_cmd reuseWrapper ``FalconQ64.Refine.SignEntry.sign_prepared_eq
run_cmd reuseWrapper ``FalconQ64.Refine.SignEntry.sign_of_sign_into
run_cmd reuseWrapper ``FalconQ64.Refine.SignEntry.attempt_at_limit

end FalconQ64.Refine.WithSource
