import LeanChecker
open Lean
#eval do
  replayFromImports `Batch2Online
  IO.println "replayed Batch2Online"
  replayFromImports `Batch2OnlineBayes
  IO.println "replayed Batch2OnlineBayes"
  replayFromImports `Batch2OnlineChoice
  IO.println "replayed Batch2OnlineChoice"
  replayFromImports `Batch2Saturate
  IO.println "replayed Batch2Saturate"
  replayFromImports `Edge2Boundary
  IO.println "replayed Edge2Boundary"
  replayFromImports `Edge2BoundaryDepth
  IO.println "replayed Edge2BoundaryDepth"
  replayFromImports `Edge2BoundaryErrors
  IO.println "replayed Edge2BoundaryErrors"
  replayFromImports `Edge2BoundaryFinite
  IO.println "replayed Edge2BoundaryFinite"
  replayFromImports `Edge2BoundaryOptimum
  IO.println "replayed Edge2BoundaryOptimum"
  replayFromImports `Edge2BoundaryParams
  IO.println "replayed Edge2BoundaryParams"
