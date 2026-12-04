import LeanChecker
open Lean
#eval do
  let modules : List String := ["GapNoise", "GapRadLinear", "GapExecProtocol", "GapTierLevels", "GapCutProgress", "GapTierReliability", "GapEndLowerBlock", "GapEndUniformPhase", "GapEndScore", "GapEndPick", "GapRationalDirectional"]
  for m in modules do
    replayFromImports m.toName
    IO.println s!"checked {m}"
