import LeanChecker
open Lean
#eval do
  let modules : List String := ["GapNoiseEmpirical", "GapRadMax", "GapCutLocal", "GapExecCenterActual", "GapTierProbe", "GapThresholdNoise", "GapRadScale", "GapEndProposal", "GapEndPhase", "GapEndPaidMany", "GapRationalScale"]
  for m in modules do
    replayFromImports m.toName
    IO.println s!"checked {m}"
