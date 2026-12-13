import LeanChecker
open Lean
#eval do
  replayFromImports `R5Sharp
  IO.println "replayed R5Sharp"
  replayFromImports `R5Supply
  IO.println "replayed R5Supply"
  replayFromImports `R5Survive
  IO.println "replayed R5Survive"
