import LeanChecker
open Lean
#eval do
  let modules : List String := ["GapRadBoth", "GapRadSign", "GapCut", "GapExecTree", "GapTierMeasured", "GapThresholdPay", "GapTierRisk", "GapEndSelect", "GapEndPublic", "GapEndPaidBridge", "GapRationalProtocol"]
  for m in modules do
    replayFromImports m.toName
    IO.println s!"checked {m}"
