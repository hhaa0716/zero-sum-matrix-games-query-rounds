import LeanChecker
open Lean
#eval do
  replayFromImports `J5Audit
  IO.println "replayed J5Audit"
  replayFromImports `J5Complete
  IO.println "replayed J5Complete"
  replayFromImports `J5Terminal
  IO.println "replayed J5Terminal"
  replayFromImports `M5Budget
  IO.println "replayed M5Budget"
  replayFromImports `M5FirstStop
  IO.println "replayed M5FirstStop"
  replayFromImports `M5Honest
  IO.println "replayed M5Honest"
  replayFromImports `M5LP
  IO.println "replayed M5LP"
  replayFromImports `M5TheoremOne
  IO.println "replayed M5TheoremOne"
  replayFromImports `R5Advice
  IO.println "replayed R5Advice"
  replayFromImports `R5Balanced
  IO.println "replayed R5Balanced"
