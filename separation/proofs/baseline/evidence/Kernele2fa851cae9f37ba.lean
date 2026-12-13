import LeanChecker
open Lean
#eval do
  replayFromImports `V2Converse
  IO.println "replayed V2Converse"
  replayFromImports `V2Distribution
  IO.println "replayed V2Distribution"
  replayFromImports `V2Fine
  IO.println "replayed V2Fine"
  replayFromImports `V2Finite
  IO.println "replayed V2Finite"
  replayFromImports `V2Game
  IO.println "replayed V2Game"
  replayFromImports `V2Hybrid
  IO.println "replayed V2Hybrid"
  replayFromImports `V2Linear
  IO.println "replayed V2Linear"
  replayFromImports `V2Lines
  IO.println "replayed V2Lines"
  replayFromImports `V2Nodes
  IO.println "replayed V2Nodes"
  replayFromImports `V2Priors
  IO.println "replayed V2Priors"
