import LeanChecker
open Lean
#eval do
  let modules : List String := ["GapNoiseJoint", "GapRadClass", "GapProbeFitLaw", "GapExecLayout", "GapCutFit", "GapThresholdOne", "GapTierMain", "GapEndPhaseRun", "GapEndPhaseRisk", "GapEndDualPaid", "GapExtremeMax"]
  for m in modules do
    replayFromImports m.toName
    IO.println s!"checked {m}"
