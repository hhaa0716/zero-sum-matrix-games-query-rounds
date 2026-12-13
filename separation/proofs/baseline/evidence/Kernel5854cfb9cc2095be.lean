import LeanChecker
open Lean
#eval do
  replayFromImports `B6Polynomial
  IO.println "replayed B6Polynomial"
  replayFromImports `Batch2Apps
  IO.println "replayed Batch2Apps"
  replayFromImports `Batch2Increment
  IO.println "replayed Batch2Increment"
  replayFromImports `Batch2Lower
  IO.println "replayed Batch2Lower"
  replayFromImports `Batch2Prefix
  IO.println "replayed Batch2Prefix"
  replayFromImports `Batch2Randomized
  IO.println "replayed Batch2Randomized"
  replayFromImports `H8Count
  IO.println "replayed H8Count"
  replayFromImports `H8End
  IO.println "replayed H8End"
  replayFromImports `V9Critical
  IO.println "replayed V9Critical"
  replayFromImports `V9Span
  IO.println "replayed V9Span"
