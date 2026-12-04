import LeanChecker
open Lean
#eval do
  let modules : List String := ["DiagCompose", "DiagAlgorithm", "DiagParams", "DiagWindowDecode", "DiagTwoRate", "DiagGoodHistory", "DiagTrialProbability", "DiagFine", "DiagCoarseCost", "DiagProduct", "DiagonalConfidence", "DiagSpeed", "DiagonalBudgetArithmetic", "DiagonalInterpolate", "DiagonalBinaryLower"]
  for m in modules do
    replayFromImports m.toName
    IO.println s!"checked {m}"
