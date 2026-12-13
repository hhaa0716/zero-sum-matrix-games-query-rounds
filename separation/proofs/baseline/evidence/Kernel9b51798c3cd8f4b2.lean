import LeanChecker
open Lean
#eval do
  replayFromImports `Edge2CoarseCoins
  IO.println "replayed Edge2CoarseCoins"
  replayFromImports `Edge2CoarseColumn
  IO.println "replayed Edge2CoarseColumn"
  replayFromImports `Edge2CoarseFinite
  IO.println "replayed Edge2CoarseFinite"
  replayFromImports `Edge2CoarseGrowth
  IO.println "replayed Edge2CoarseGrowth"
  replayFromImports `Edge2CoarseKernel
  IO.println "replayed Edge2CoarseKernel"
  replayFromImports `Edge2CoarseMarks
  IO.println "replayed Edge2CoarseMarks"
  replayFromImports `Edge2CoarseRow
  IO.println "replayed Edge2CoarseRow"
  replayFromImports `Edge2CoarseSmall
  IO.println "replayed Edge2CoarseSmall"
  replayFromImports `Edge2CoarseSmooth
  IO.println "replayed Edge2CoarseSmooth"
  replayFromImports `Edge2CoarseSmoothLaw
  IO.println "replayed Edge2CoarseSmoothLaw"
