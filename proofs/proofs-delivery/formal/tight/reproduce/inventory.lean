import TightValueMain
import TightPublicFamily
import TightLargeBinaryCost
import Lean
open Lean
run_cmd
  let env ← getEnv
  let modules : List String := ["TightCompression", "TightMWBasic", "TightMWReadout", "TightBinaryModel", "TightPool", "TightCross", "TightState", "TightBlock", "TightWeights", "TightOuter", "TightImplemented", "TightFlat", "TightPoolLaw", "TightPoolPair", "TightTape", "TightMWPotential", "TightMWScalar", "TightMWMarkov", "TightMWIdeal", "TightProbability", "TightActualBinary", "TightParams", "TightGeometric", "TightParamBounds", "TightGeneralParams", "TightTails", "TightFullTable", "TightBudgetLower", "TightValueBounds", "TightValueMain", "TightPrefixRead", "TightPrefixSearch", "TightNativeProbe", "TightLineRule", "TightTerminalRead", "TightSmallOracle", "TightPrefixCost", "TightFamilyValue", "TightBatchMachine", "TightSparsePolicy", "TightFamilyCertificate", "TightFamilySparseRun", "TightBinaryReader", "TightFamilyLargeRun", "TightPublicFamily", "TightLargeBinaryCost"]
  for n in modules do
    let some idx := env.getModuleIdx? n.toName | throwError "missing module {n}"
    for nm in env.header.moduleData[idx.toNat]!.constNames do
      let some ci := env.find? nm | continue
      if ci.isTheorem && !nm.isInternal && !isPrivateName nm then
        IO.println s!"DECL {n} {nm}"
