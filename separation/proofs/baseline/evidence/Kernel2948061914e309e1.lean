import LeanChecker
open Lean
#eval do
  replayFromImports `Batch2Series
  IO.println "replayed Batch2Series"
  replayFromImports `Batch2Session
  IO.println "replayed Batch2Session"
  replayFromImports `Batch2Side
  IO.println "replayed Batch2Side"
  replayFromImports `Batch2Stop
  IO.println "replayed Batch2Stop"
  replayFromImports `Batch2Tests
  IO.println "replayed Batch2Tests"
  replayFromImports `Batch2Tree
  IO.println "replayed Batch2Tree"
  replayFromImports `Batch2View
  IO.println "replayed Batch2View"
  replayFromImports `Batch2World
  IO.println "replayed Batch2World"
  replayFromImports `C5Rates
  IO.println "replayed C5Rates"
  replayFromImports `Edge2Stair
  IO.println "replayed Edge2Stair"
