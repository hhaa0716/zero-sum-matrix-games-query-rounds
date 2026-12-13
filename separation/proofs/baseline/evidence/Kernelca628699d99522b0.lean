import LeanChecker
open Lean
#eval do
  replayFromImports `Batch2Minimax
  IO.println "replayed Batch2Minimax"
  replayFromImports `Batch2Observe
  IO.println "replayed Batch2Observe"
  replayFromImports `Batch2Ordinary
  IO.println "replayed Batch2Ordinary"
  replayFromImports `Batch2Orthogonal
  IO.println "replayed Batch2Orthogonal"
  replayFromImports `Batch2Packet
  IO.println "replayed Batch2Packet"
  replayFromImports `Batch2Pair
  IO.println "replayed Batch2Pair"
  replayFromImports `Batch2Play
  IO.println "replayed Batch2Play"
  replayFromImports `Batch2Policy
  IO.println "replayed Batch2Policy"
  replayFromImports `Batch2Posterior
  IO.println "replayed Batch2Posterior"
  replayFromImports `Batch2Predictable
  IO.println "replayed Batch2Predictable"
