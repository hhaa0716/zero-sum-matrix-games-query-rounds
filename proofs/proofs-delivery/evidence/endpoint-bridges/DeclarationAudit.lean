import Lean
import Lean.Util.CollectAxioms
import Endpoint14.AddressBridge
import Endpoint14.Coupling
import Endpoint14.ParameterBridge

open Lean
run_cmd do
  let env ← getEnv
  let mods : List String := ["Endpoint14.AddressBridge", "Endpoint14.Coupling", "Endpoint14.ParameterBridge"]
  for mod in mods do
    let some idx := env.getModuleIdx? mod.toName | throwError "missing {mod}"
    let data := env.header.moduleData[idx.toNat]!
    IO.println s!"MODULE\t{mod}"
    for n in data.constNames do
      let some ci := env.find? n | throwError "missing {n}"
      if ci.isAxiom then throwError "new axiom {n}"
      unless ci.isTheorem do continue
      let axs ← Lean.collectAxioms n
      let names := String.intercalate "," (axs.toList.map toString)
      IO.println s!"THEOREM\t{mod}\t{n}\t{names}"
