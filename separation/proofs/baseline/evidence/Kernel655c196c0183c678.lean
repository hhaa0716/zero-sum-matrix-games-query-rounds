import LeanChecker
open Lean
#eval do
  replayFromImports `M5Risk
  IO.println "replayed M5Risk"
  replayFromImports `M5Rule
  IO.println "replayed M5Rule"
  replayFromImports `M5Run
  IO.println "replayed M5Run"
  replayFromImports `M5Seven
  IO.println "replayed M5Seven"
  replayFromImports `M5Six
  IO.println "replayed M5Six"
  replayFromImports `M5Tuning
  IO.println "replayed M5Tuning"
  replayFromImports `M5Valid
  IO.println "replayed M5Valid"
  replayFromImports `M5Walk
  IO.println "replayed M5Walk"
  replayFromImports `Q5Action
  IO.println "replayed Q5Action"
  replayFromImports `Q5Aim
  IO.println "replayed Q5Aim"
