import LeanChecker
open Lean
#eval do
  replayFromImports `Edge2Fine
  IO.println "replayed Edge2Fine"
  replayFromImports `Edge2Game
  IO.println "replayed Edge2Game"
  replayFromImports `Edge2HullLaw
  IO.println "replayed Edge2HullLaw"
  replayFromImports `Edge2Kernel
  IO.println "replayed Edge2Kernel"
  replayFromImports `Edge2Marks
  IO.println "replayed Edge2Marks"
  replayFromImports `Edge2Moments
  IO.println "replayed Edge2Moments"
  replayFromImports `Edge2Potential
  IO.println "replayed Edge2Potential"
  replayFromImports `Edge2Reward
  IO.println "replayed Edge2Reward"
  replayFromImports `Edge2Row
  IO.println "replayed Edge2Row"
  replayFromImports `Edge2Sample
  IO.println "replayed Edge2Sample"
