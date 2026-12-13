import LeanChecker
open Lean
#eval do
  replayFromImports `R5Twin
  IO.println "replayed R5Twin"
  replayFromImports `R5Values
  IO.println "replayed R5Values"
