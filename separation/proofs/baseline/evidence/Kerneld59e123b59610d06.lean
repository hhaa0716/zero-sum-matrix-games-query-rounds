import LeanChecker
open Lean
#eval do
  replayFromImports `AdaptiveMoment
  IO.println "replayed AdaptiveMoment"
  replayFromImports `Batch2Block
  IO.println "replayed Batch2Block"
  replayFromImports `Batch2Clock
  IO.println "replayed Batch2Clock"
  replayFromImports `Batch2Compiler
  IO.println "replayed Batch2Compiler"
  replayFromImports `Batch2Count
  IO.println "replayed Batch2Count"
  replayFromImports `Batch2Decode
  IO.println "replayed Batch2Decode"
  replayFromImports `Batch2Delayed
  IO.println "replayed Batch2Delayed"
  replayFromImports `Batch2FPApply
  IO.println "replayed Batch2FPApply"
  replayFromImports `Batch2FPBrouwer
  IO.println "replayed Batch2FPBrouwer"
  replayFromImports `Batch2FPHomeo
  IO.println "replayed Batch2FPHomeo"
