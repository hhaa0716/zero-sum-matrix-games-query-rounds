import LeanChecker
open Lean
#eval do
  let modules : List String := ["GapInterDefs", "GapProbeMarginal", "GapRadGhostProduct", "GapEntropy", "GapTierFirst", "GapTierFirstUse", "GapTierCompose", "GapEndLowerCost", "GapEndUniformMany", "GapEndPhaseConfidence", "GapEndResult", "GapGameDenominator"]
  for m in modules do
    replayFromImports m.toName
    IO.println s!"checked {m}"
