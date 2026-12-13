import LeanChecker
open Lean
#eval do
  replayFromImports `Batch2Program
  IO.println "replayed Batch2Program"
  replayFromImports `Batch2Proposal
  IO.println "replayed Batch2Proposal"
  replayFromImports `Batch2Raw
  IO.println "replayed Batch2Raw"
  replayFromImports `Batch2Realize
  IO.println "replayed Batch2Realize"
  replayFromImports `Batch2Replay
  IO.println "replayed Batch2Replay"
  replayFromImports `Batch2Reward
  IO.println "replayed Batch2Reward"
  replayFromImports `Batch2Route
  IO.println "replayed Batch2Route"
  replayFromImports `Batch2Samples
  IO.println "replayed Batch2Samples"
  replayFromImports `Batch2Scale
  IO.println "replayed Batch2Scale"
  replayFromImports `Batch2Scene
  IO.println "replayed Batch2Scene"
