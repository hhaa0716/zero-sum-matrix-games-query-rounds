import LeanChecker
open Lean
#eval do
  let modules : List String := ["GapNoiseTree", "GapRadShell", "GapExecSolver", "GapTierPartition", "GapCutRepresent", "GapThresholdLeaf", "GapTierNumbers", "GapEndUniformBridge", "GapEndPhaseStop", "GapEndObservable", "GapGameLP"]
  for m in modules do
    replayFromImports m.toName
    IO.println s!"checked {m}"
