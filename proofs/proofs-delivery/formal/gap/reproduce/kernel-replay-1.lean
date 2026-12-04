import LeanChecker
open Lean
#eval do
  let modules : List String := ["GapInterFinite", "GapRadHinge", "GapRadConcentration", "GapEntropyTail", "GapTierLog", "GapThresholdGood", "GapTightPilot", "GapEndLowerBand", "GapEndHistoryMeas", "GapEndLaw", "GapEndResultMeas", "GapRationalSparse"]
  for m in modules do
    replayFromImports m.toName
    IO.println s!"checked {m}"
