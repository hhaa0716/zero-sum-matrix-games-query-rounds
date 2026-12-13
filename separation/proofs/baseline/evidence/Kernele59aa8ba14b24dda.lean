import LeanChecker
open Lean
#eval do
  replayFromImports `M5Round
  IO.println "replayed M5Round"
  replayFromImports `M5Table
  IO.println "replayed M5Table"
