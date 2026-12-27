/-
Check the entire project closure of the selected FalconQ64 entry point.
This consumer uses the kernel environment for module membership and
Lean's axiom collector for dependencies. No project proof imports it.
-/
import FalconQ64
import Lean

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let std := [`propext, `Classical.choice, `Quot.sound]
  let ext := [`shake.Shake256, `shake.Shake256Reader,
    `shake.Shake256.Insts.CoreDefaultDefault.default, `shake.Shake256.update,
    `shake.Shake256.finalize_xof, `shake.Shake256Reader.read,
    `shake.Shake256Reader.clear, `signing.xof]
  let env ← getEnv
  let kernel := env.toKernelEnv
  let mut found : List Name := []
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  let mut proofs : Nat := 0
  let mut withExternal : Nat := 0
  let mut errors : Nat := 0
  for modName in env.header.moduleNames, md in env.header.moduleData do
    unless (`FalconQ64).isPrefixOf modName do continue
    modules := modules + 1
    let pureModule := (`FalconQ64.Cert).isPrefixOf modName ||
      (`FalconQ64.Math).isPrefixOf modName
    for declName in md.constNames do
      let some ci := kernel.find? declName | throwError "missing {declName} in {modName}"
      declarations := declarations + 1
      if let .axiomInfo _ := ci then
        unless ext.contains declName && (`FalconQ64.Generated).isPrefixOf modName do
          throwError "unexpected axiom declaration {declName} in {modName}"
        found := declName :: found
      if let .thmInfo _ := ci then proofs := proofs + 1
      let mut external := false
      for ax in (← collectAxioms declName) do
        if std.contains ax then continue
        if ext.contains ax && !pureModule then
          external := true
        else
          if errors < 20 then
            logInfo m!"unexpected dependency {ax} in {modName} declaration {declName}"
          errors := errors + 1
      if external then withExternal := withExternal + 1
  for declName in ext do
    unless found.contains declName do throwError "missing external declaration {declName}"
  unless found.length == ext.length do throwError "unexpected list of external declarations {found}"
  if errors > 0 then throwError "{errors} unexpected axiom dependencies"
  logInfo m!"INVENTORY modules={modules} declarations={declarations} proofs={proofs} external={withExternal} axioms={found.length}"
