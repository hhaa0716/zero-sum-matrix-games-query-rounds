import LeanChecker
open Lean
#eval do
  replayFromImports `J5Edge
  IO.println "replayed J5Edge"
  replayFromImports `J5ExactParams
  IO.println "replayed J5ExactParams"
  replayFromImports `J5Exceptional
  IO.println "replayed J5Exceptional"
  replayFromImports `J5Finite
  IO.println "replayed J5Finite"
  replayFromImports `J5Games
  IO.println "replayed J5Games"
  replayFromImports `J5Ghost
  IO.println "replayed J5Ghost"
  replayFromImports `J5Hull
  IO.println "replayed J5Hull"
  replayFromImports `J5Hybrid
  IO.println "replayed J5Hybrid"
  replayFromImports `J5Lower
  IO.println "replayed J5Lower"
  replayFromImports `J5Mom
  IO.println "replayed J5Mom"
