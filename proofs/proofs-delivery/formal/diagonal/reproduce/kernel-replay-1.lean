import LeanChecker
open Lean
#eval do
  let modules : List String := ["DiagGridProb", "DiagonalCoarse", "DiagCoarseStage", "DiagWindowExecution", "DiagTrialEnd", "DiagPolicyRound", "DiagParamFacts", "DiagFiniteUpper", "DiagParameter", "DiagonalDraws", "DiagActualDraws", "DiagTotals", "DiagonalGateParameters", "DiagFrontBridge", "DiagonalValueMain"]
  for m in modules do
    replayFromImports m.toName
    IO.println s!"checked {m}"
