import LeanChecker
open Lean
#eval do
  replayFromImports `VSepResults
  IO.println "replayed VSepResults"
  replayFromImports `VSepApply
  IO.println "replayed VSepApply"
  replayFromImports `Sharp20
  IO.println "replayed Sharp20"
  replayFromImports `RatioFinal
  IO.println "replayed RatioFinal"
