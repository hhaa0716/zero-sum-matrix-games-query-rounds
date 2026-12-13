import LeanChecker
open Lean
#eval do
  replayFromImports `R5GridBudget
  IO.println "replayed R5GridBudget"
  replayFromImports `R5Growth
  IO.println "replayed R5Growth"
  replayFromImports `R5Hard
  IO.println "replayed R5Hard"
  replayFromImports `R5HardPublic
  IO.println "replayed R5HardPublic"
  replayFromImports `R5Hidden
  IO.println "replayed R5Hidden"
  replayFromImports `R5Leaf
  IO.println "replayed R5Leaf"
  replayFromImports `R5LeafGame
  IO.println "replayed R5LeafGame"
  replayFromImports `R5Log
  IO.println "replayed R5Log"
  replayFromImports `R5Lower
  IO.println "replayed R5Lower"
  replayFromImports `R5Mask
  IO.println "replayed R5Mask"
