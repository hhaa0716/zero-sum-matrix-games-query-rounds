import LeanChecker
open Lean
#eval do
  let modules : List String := ["GapMaskLocalValueMain", "GapMaskRandomTwo", "GapMaskGuard", "GapMaskGuardMain", "GapMaskLocalValueGap", "NeedleBoard", "NeedleTwo", "NeedleSharp", "NeedleWing", "NeedleWingMain"]
  for m in modules do
    replayFromImports m.toName
    IO.println s!"checked {m}"
