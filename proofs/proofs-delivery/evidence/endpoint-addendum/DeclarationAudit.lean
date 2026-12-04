import Lean
import Lean.Util.CollectAxioms
import AdaptiveTranscript
import Endpoint14
import Endpoint14.Amortized
import Endpoint14.BatchSample
import Endpoint14.Calibration
import Endpoint14.Copies
import Endpoint14.Density
import Endpoint14.Examples
import Endpoint14.Fibers
import Endpoint14.FreshGuess
import Endpoint14.Midpoint
import Endpoint14.Phase
import Endpoint14.Projection
import Endpoint14.ReplayPhase
import Endpoint14.Separation
import Endpoint14.TreeDual
import Endpoint14.TreeInstance
import Endpoint14.TreeWeights
import Endpoint14.Weights
import Endpoint14.WordFamily
import HiddenPathValues

open Lean
run_cmd do
  let env ← getEnv
  let mods : List String := ["AdaptiveTranscript", "Endpoint14", "Endpoint14.Amortized", "Endpoint14.BatchSample", "Endpoint14.Calibration", "Endpoint14.Copies", "Endpoint14.Density", "Endpoint14.Examples", "Endpoint14.Fibers", "Endpoint14.FreshGuess", "Endpoint14.Midpoint", "Endpoint14.Phase", "Endpoint14.Projection", "Endpoint14.ReplayPhase", "Endpoint14.Separation", "Endpoint14.TreeDual", "Endpoint14.TreeInstance", "Endpoint14.TreeWeights", "Endpoint14.Weights", "Endpoint14.WordFamily", "HiddenPathValues"]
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
