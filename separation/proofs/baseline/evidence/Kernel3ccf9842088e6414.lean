import LeanChecker
open Lean
#eval do
  replayFromImports `Q5Queue
  IO.println "replayed Q5Queue"
  replayFromImports `Q5Regret
  IO.println "replayed Q5Regret"
  replayFromImports `Q5Resolve
  IO.println "replayed Q5Resolve"
  replayFromImports `Q5Sixteen
  IO.println "replayed Q5Sixteen"
  replayFromImports `Q5Table
  IO.println "replayed Q5Table"
  replayFromImports `Q5Timing
  IO.println "replayed Q5Timing"
  replayFromImports `Q5Wait
  IO.println "replayed Q5Wait"
  replayFromImports `R5Blind
  IO.println "replayed R5Blind"
  replayFromImports `R5Cell
  IO.println "replayed R5Cell"
  replayFromImports `R5Count
  IO.println "replayed R5Count"
