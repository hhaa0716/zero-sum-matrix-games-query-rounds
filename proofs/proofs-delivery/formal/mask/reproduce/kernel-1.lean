import LeanChecker
open Lean
#eval do
  let modules : List String := ["GapMaskRandomBoard", "GapMaskRandomRead", "GapMaskRandomLaw", "GapMaskOccupancy", "GapMaskRandomMain", "GapMaskRandomTier", "GapMaskPoolScale", "GapMaskRandomScheduled", "GapMaskLocalValueBoard", "GapMaskLocalValueCount"]
  for m in modules do
    replayFromImports m.toName
    IO.println s!"checked {m}"
