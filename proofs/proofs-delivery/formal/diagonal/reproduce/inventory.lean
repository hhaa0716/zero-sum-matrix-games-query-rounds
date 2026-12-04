import DiagonalValueMain
import Lean
open Lean
run_cmd
  let env ← getEnv
  let modules : List String := ["DiagCompose", "DiagGridProb", "DiagAlgorithm", "DiagonalCoarse", "DiagParams", "DiagCoarseStage", "DiagWindowDecode", "DiagWindowExecution", "DiagTwoRate", "DiagTrialEnd", "DiagGoodHistory", "DiagPolicyRound", "DiagTrialProbability", "DiagParamFacts", "DiagFine", "DiagFiniteUpper", "DiagCoarseCost", "DiagParameter", "DiagProduct", "DiagonalDraws", "DiagonalConfidence", "DiagActualDraws", "DiagSpeed", "DiagTotals", "DiagonalBudgetArithmetic", "DiagonalGateParameters", "DiagonalInterpolate", "DiagFrontBridge", "DiagonalBinaryLower", "DiagonalValueMain"]
  for n in modules do
    let some idx := env.getModuleIdx? n.toName | throwError "missing module {n}"
    for nm in env.header.moduleData[idx.toNat]!.constNames do
      let some ci := env.find? nm | continue
      if ci.isTheorem && !nm.isInternal && !isPrivateName nm then
        IO.println s!"DECL {n} {nm}"
