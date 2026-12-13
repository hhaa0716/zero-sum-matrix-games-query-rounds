import LeanChecker
open Lean
#eval do
  replayFromImports `B6Blocks
  IO.println "replayed B6Blocks"
  replayFromImports `B6Caps
  IO.println "replayed B6Caps"
  replayFromImports `B6End
  IO.println "replayed B6End"
  replayFromImports `B6Sharp
  IO.println "replayed B6Sharp"
  replayFromImports `B6Time
  IO.println "replayed B6Time"
  replayFromImports `B6Transfer
  IO.println "replayed B6Transfer"
  replayFromImports `Batch2Closed
  IO.println "replayed Batch2Closed"
  replayFromImports `Batch2Critical
  IO.println "replayed Batch2Critical"
  replayFromImports `Batch2Exists
  IO.println "replayed Batch2Exists"
  replayFromImports `Batch2FPPrep
  IO.println "replayed Batch2FPPrep"
