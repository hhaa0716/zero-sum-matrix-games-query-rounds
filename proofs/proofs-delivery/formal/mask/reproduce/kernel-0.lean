import LeanChecker
open Lean
#eval do
  let modules : List String := ["GapMaskAverage", "GapMaskProbe", "GapMaskCube", "GapMaskOracle", "GapMaskAdaptive", "GapMaskMain", "GapMaskWeighted", "GapMaskWeightCost", "GapMaskExpected", "GapMaskSchedule"]
  for m in modules do
    replayFromImports m.toName
    IO.println s!"checked {m}"
