import LeanChecker
open Lean
#eval do
  replayFromImports `M5Seed
  IO.println "replayed M5Seed"
  replayFromImports `M5Sides
  IO.println "replayed M5Sides"
  replayFromImports `M5Signal
  IO.println "replayed M5Signal"
  replayFromImports `M5Size
  IO.println "replayed M5Size"
  replayFromImports `M5Slots
  IO.println "replayed M5Slots"
  replayFromImports `M5Stage
  IO.println "replayed M5Stage"
  replayFromImports `M5Stages
  IO.println "replayed M5Stages"
  replayFromImports `M5Staircase
  IO.println "replayed M5Staircase"
  replayFromImports `M5Tax
  IO.println "replayed M5Tax"
  replayFromImports `M5Thin
  IO.println "replayed M5Thin"
