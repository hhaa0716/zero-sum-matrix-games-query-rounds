import GapMaskExpected
import GapMaskSchedule
import GapMaskRandomScheduled
import GapMaskRandomTwo
import GapMaskGuardMain
import GapMaskLocalValueGap
import NeedleOptimal
import GapCertMain
import GapCertCount
import GapScalarMain
import Lean
open Lean
run_cmd
  let env ← getEnv
  let modules : List String := ["GapMaskAverage", "GapMaskProbe", "GapMaskCube", "GapMaskOracle", "GapMaskAdaptive", "GapMaskMain", "GapMaskWeighted", "GapMaskWeightCost", "GapMaskExpected", "GapMaskSchedule", "GapMaskRandomBoard", "GapMaskRandomRead", "GapMaskRandomLaw", "GapMaskOccupancy", "GapMaskRandomMain", "GapMaskRandomTier", "GapMaskPoolScale", "GapMaskRandomScheduled", "GapMaskLocalValueBoard", "GapMaskLocalValueCount", "GapMaskLocalValueMain", "GapMaskRandomTwo", "GapMaskGuard", "GapMaskGuardMain", "GapMaskLocalValueGap", "NeedleBoard", "NeedleTwo", "NeedleSharp", "NeedleWing", "NeedleWingMain", "NeedleOptimal", "GapCertGap", "GapCertSampling", "GapCertQueries", "GapCertAccuracy", "GapCertActual", "GapCertMain", "GapCertCount", "GapScalarBoard", "GapScalarSquare", "GapScalarMask", "GapScalarNative", "GapScalarTail", "GapScalarMoment", "GapScalarTailLaw", "GapScalarScale", "CertLowerMixture", "GapScalarTest", "GapScalarRisk", "GapScalarMain"]
  for n in modules do
    let some idx := env.getModuleIdx? n.toName | throwError "missing module {n}"
    for nm in env.header.moduleData[idx.toNat]!.constNames do
      let some ci := env.find? nm | continue
      if let .axiomInfo _ := ci then
        IO.println s!"NEW_AXIOM {n} {nm}"
      if ci.isTheorem && !nm.isInternal && !isPrivateName nm then
        IO.println s!"DECL {n} {nm}"
