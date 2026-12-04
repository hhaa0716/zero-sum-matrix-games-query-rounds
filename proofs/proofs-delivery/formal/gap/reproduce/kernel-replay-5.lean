import LeanChecker
open Lean
#eval do
  let modules : List String := ["GapExecMarginal", "GapRadUniform", "GapRadPush", "GapExecCenterTree", "GapTierMeasuredCore", "GapThresholdHistory", "GapTierNumerics", "GapEndWeights", "GapEndRates", "GapEndImplemented", "GapRationalReadout"]
  for m in modules do
    replayFromImports m.toName
    IO.println s!"checked {m}"
