import LeanChecker
open Lean
#eval do
  let modules : List String := ["GapNoiseMain", "GapRadProduct", "GapTierCost", "GapTierParams", "GapCutIndex", "GapTierMeas", "GapEndLowerEmulate", "GapEndManyBound", "GapEndPhaseMany", "GapRationalSparseGeometry", "GapRationalMinor"]
  for m in modules do
    replayFromImports m.toName
    IO.println s!"checked {m}"
