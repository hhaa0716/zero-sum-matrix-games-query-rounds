import LeanChecker
open Lean
#eval do
  let modules : List String := ["GapInterMain", "GapRadOpponent", "GapRadLayer", "GapExecCenter", "GapTierWidth", "GapThresholdProbability", "GapTierPrecision", "GapEndLowerTrivial", "GapEndMargin", "GapEndProtocol", "GapEndModelCap", "GapRationalSupportBridge"]
  for m in modules do
    replayFromImports m.toName
    IO.println s!"checked {m}"
