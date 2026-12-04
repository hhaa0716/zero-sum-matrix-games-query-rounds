import LeanChecker
open Lean
#eval do
  let modules : List String := ["GapThresholdCoverTree", "GapRadListProduct", "GapTierTrial", "GapExecCenterCut", "GapProbeRepresent", "GapTightPilotDefs", "GapEndLowerParam", "GapEndFinitePhase", "GapEndPhasePotential", "GapEndDualReport", "GapBoundedCramer"]
  for m in modules do
    replayFromImports m.toName
    IO.println s!"checked {m}"
