import LeanChecker
open Lean
#eval do
  let modules : List String := ["GapNoiseCoupled", "GapRadGhost", "GapTierPilotScale", "GapTierPhysical", "GapCutIndexedFit", "GapTierWindow", "GapEndLowerFinite", "GapEndPhaseManyCore", "GapEndPotential", "GapEndSymmetry", "GapRationalVertex"]
  for m in modules do
    replayFromImports m.toName
    IO.println s!"checked {m}"
