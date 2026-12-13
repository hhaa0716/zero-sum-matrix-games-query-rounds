import LeanChecker
open Lean
#eval do
  replayFromImports `Batch2FPSperner
  IO.println "replayed Batch2FPSperner"
  replayFromImports `Batch2Fibre
  IO.println "replayed Batch2Fibre"
  replayFromImports `Batch2Final
  IO.println "replayed Batch2Final"
  replayFromImports `Batch2Grid
  IO.println "replayed Batch2Grid"
  replayFromImports `Batch2History
  IO.println "replayed Batch2History"
  replayFromImports `Batch2Info
  IO.println "replayed Batch2Info"
  replayFromImports `Batch2Kernel
  IO.println "replayed Batch2Kernel"
  replayFromImports `Batch2Law
  IO.println "replayed Batch2Law"
  replayFromImports `Batch2Lot
  IO.println "replayed Batch2Lot"
  replayFromImports `Batch2Machine
  IO.println "replayed Batch2Machine"
