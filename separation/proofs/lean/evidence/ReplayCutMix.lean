import LeanChecker
open Lean
#eval do
  replayFromImports `CutMix
  IO.println "replayed CutMix"
  replayFromImports `HybShared
  IO.println "replayed HybShared"
  replayFromImports `HybTree
  IO.println "replayed HybTree"
  replayFromImports `HybCompare
  IO.println "replayed HybCompare"
  replayFromImports `HybFinal
  IO.println "replayed HybFinal"
  replayFromImports `PriOuter
  IO.println "replayed PriOuter"
  replayFromImports `PriSize
  IO.println "replayed PriSize"
  replayFromImports `RateScaleBase
  IO.println "replayed RateScaleBase"
