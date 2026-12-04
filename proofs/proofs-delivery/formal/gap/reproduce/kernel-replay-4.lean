import LeanChecker
open Lean
#eval do
  let modules : List String := ["GapExecDraw", "GapRadLayerFit", "GapRadRadius", "GapExecCenterPath", "GapTierMeasuredSum", "GapThresholdIndex", "GapTierBalance", "GapEndUniform", "GapEndTerminal", "GapEndDual", "GapEndLowerMatched"]
  for m in modules do
    replayFromImports m.toName
    IO.println s!"checked {m}"
