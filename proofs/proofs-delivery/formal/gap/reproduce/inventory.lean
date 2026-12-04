import GapInterMain
import GapTierMain
import GapEndLowerMatched
import GapRationalSparse
import GapRationalSupportBridge
import Lean
open Lean
run_cmd
  let env ← getEnv
  let modules : List String := ["GapInterDefs", "GapInterFinite", "GapInterCost", "GapInterMain", "GapExecDraw", "GapExecMarginal", "GapRadBoth", "GapNoiseEmpirical", "GapNoiseTree", "GapNoiseJoint", "GapNoise", "GapNoiseMain", "GapNoiseCoupled", "GapThresholdCoverTree", "GapProbeMarginal", "GapRadHinge", "GapRadBoost", "GapRadOpponent", "GapRadLayerFit", "GapRadUniform", "GapRadSign", "GapRadMax", "GapRadShell", "GapRadClass", "GapRadLinear", "GapRadProduct", "GapRadGhost", "GapRadListProduct", "GapRadGhostProduct", "GapRadConcentration", "GapRadDeviation", "GapRadLayer", "GapRadRadius", "GapRadPush", "GapCut", "GapCutLocal", "GapExecSolver", "GapProbeFitLaw", "GapExecProtocol", "GapTierCost", "GapTierPilotScale", "GapTierTrial", "GapEntropy", "GapEntropyTail", "GapEntropyPath", "GapExecCenter", "GapExecCenterPath", "GapExecCenterTree", "GapExecTree", "GapExecCenterActual", "GapTierPartition", "GapExecLayout", "GapTierLevels", "GapTierParams", "GapTierPhysical", "GapExecCenterCut", "GapTierFirst", "GapTierLog", "GapTierSum", "GapTierWidth", "GapTierMeasuredSum", "GapTierMeasuredCore", "GapTierMeasured", "GapTierProbe", "GapCutRepresent", "GapCutFit", "GapCutProgress", "GapCutIndex", "GapCutIndexedFit", "GapProbeRepresent", "GapTierFirstUse", "GapThresholdGood", "GapThresholdTransfer", "GapThresholdProbability", "GapThresholdIndex", "GapThresholdHistory", "GapThresholdPay", "GapThresholdNoise", "GapThresholdLeaf", "GapThresholdOne", "GapTierReliability", "GapTierMeas", "GapTierWindow", "GapTightPilotDefs", "GapTierCompose", "GapTightPilot", "GapTierTransfer", "GapTierPrecision", "GapTierBalance", "GapTierNumerics", "GapTierRisk", "GapRadScale", "GapTierNumbers", "GapTierMain", "GapEndLowerBlock", "GapEndLowerEmulate", "GapEndLowerFinite", "GapEndLowerParam", "GapEndLowerCost", "GapEndLowerBand", "GapEndLowerMain", "GapEndLowerTrivial", "GapEndUniform", "GapEndWeights", "GapEndSelect", "GapEndProposal", "GapEndUniformBridge", "GapEndPhaseRun", "GapEndUniformPhase", "GapEndManyBound", "GapEndPhaseManyCore", "GapEndFinitePhase", "GapEndUniformMany", "GapEndHistoryMeas", "GapEndRead", "GapEndMargin", "GapEndTerminal", "GapEndRates", "GapEndPublic", "GapEndPhase", "GapEndPhaseStop", "GapEndPhaseRisk", "GapEndScore", "GapEndPhaseMany", "GapEndPotential", "GapEndPhasePotential", "GapEndPhaseConfidence", "GapEndLaw", "GapEndBudget", "GapEndProtocol", "GapEndDual", "GapEndImplemented", "GapEndPaidBridge", "GapEndPaidMany", "GapEndObservable", "GapEndDualPaid", "GapEndPick", "GapRationalSparseGeometry", "GapEndSymmetry", "GapEndDualReport", "GapEndResult", "GapEndResultMeas", "GapEndModel", "GapEndModelCap", "GapEndLowerMatched", "GapRationalReadout", "GapRationalProtocol", "GapRationalScale", "GapGameLP", "GapExtremeMax", "GapRationalDirectional", "GapRationalMinor", "GapRationalVertex", "GapBoundedCramer", "GapGameDenominator", "GapRationalSparse", "GapRationalSupport", "GapRationalSupportBridge"]
  for n in modules do
    let some idx := env.getModuleIdx? n.toName | throwError "missing module {n}"
    for nm in env.header.moduleData[idx.toNat]!.constNames do
      let some ci := env.find? nm | continue
      if let .axiomInfo _ := ci then
        IO.println s!"NEW_AXIOM {n} {nm}"
      if ci.isTheorem && !nm.isInternal && !isPrivateName nm then
        IO.println s!"DECL {n} {nm}"
