import Lean
import Lean.Util.CollectAxioms
import AdaptiveTranscript
import Endpoint14
import Endpoint14.AddressBridge
import Endpoint14.CachedCompiler
import Endpoint14.Calibration
import Endpoint14.CausalCompiler
import Endpoint14.Coupling
import Endpoint14.Dedup
import Endpoint14.Delayed
import Endpoint14.Density
import Endpoint14.DensityEstimate
import Endpoint14.Fibers
import Endpoint14.FreshGuess
import Endpoint14.FrontFiber
import Endpoint14.LayoutIndices
import Endpoint14.LogicalSupport
import Endpoint14.OneBoard
import Endpoint14.OneDelayed
import Endpoint14.OneEndpoint
import Endpoint14.OneLower
import Endpoint14.OneParameters
import Endpoint14.OnePhysical
import Endpoint14.OneRandomized
import Endpoint14.PaperParameters
import Endpoint14.ParameterBridge
import Endpoint14.Phase
import Endpoint14.PhysicalLower
import Endpoint14.PhysicalReplay
import Endpoint14.PhysicalValues
import Endpoint14.PrefixCount
import Endpoint14.PublicRows
import Endpoint14.Randomized
import Endpoint14.ReplayPhase
import Endpoint14.SquareAdmissible
import Endpoint14.SquareDensity
import Endpoint14.SquareLayout
import Endpoint14.TreeDual
import Endpoint14.TreeSparsity
import Endpoint14.TreeWeights
import Endpoint14.Weights
import Endpoint14.WordFamily
import HiddenPathValues

open Lean
run_cmd do
  let env ← getEnv
  let mods : List String := ["AdaptiveTranscript", "Endpoint14", "Endpoint14.AddressBridge", "Endpoint14.CachedCompiler", "Endpoint14.Calibration", "Endpoint14.CausalCompiler", "Endpoint14.Coupling", "Endpoint14.Dedup", "Endpoint14.Delayed", "Endpoint14.Density", "Endpoint14.DensityEstimate", "Endpoint14.Fibers", "Endpoint14.FreshGuess", "Endpoint14.FrontFiber", "Endpoint14.LayoutIndices", "Endpoint14.LogicalSupport", "Endpoint14.OneBoard", "Endpoint14.OneDelayed", "Endpoint14.OneEndpoint", "Endpoint14.OneLower", "Endpoint14.OneParameters", "Endpoint14.OnePhysical", "Endpoint14.OneRandomized", "Endpoint14.PaperParameters", "Endpoint14.ParameterBridge", "Endpoint14.Phase", "Endpoint14.PhysicalLower", "Endpoint14.PhysicalReplay", "Endpoint14.PhysicalValues", "Endpoint14.PrefixCount", "Endpoint14.PublicRows", "Endpoint14.Randomized", "Endpoint14.ReplayPhase", "Endpoint14.SquareAdmissible", "Endpoint14.SquareDensity", "Endpoint14.SquareLayout", "Endpoint14.TreeDual", "Endpoint14.TreeSparsity", "Endpoint14.TreeWeights", "Endpoint14.Weights", "Endpoint14.WordFamily", "HiddenPathValues"]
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
