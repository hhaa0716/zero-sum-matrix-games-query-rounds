import LeanChecker
open Lean
#eval do
  replayFromImports `S4Chain
  IO.println "replayed S4Chain"
  replayFromImports `S4End
  IO.println "replayed S4End"
  replayFromImports `W4Extend
  IO.println "replayed W4Extend"
  replayFromImports `W4Pay
  IO.println "replayed W4Pay"
  replayFromImports `W4Select
  IO.println "replayed W4Select"
  replayFromImports `W4Weights
  IO.println "replayed W4Weights"
