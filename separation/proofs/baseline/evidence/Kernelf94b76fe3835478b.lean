import LeanChecker
open Lean
#eval do
  replayFromImports `C5Separation
  IO.println "replayed C5Separation"
  replayFromImports `E3Merge
  IO.println "replayed E3Merge"
  replayFromImports `E3Public
  IO.println "replayed E3Public"
  replayFromImports `Edge2AdviceExact
  IO.println "replayed Edge2AdviceExact"
  replayFromImports `Edge2AdviceFit
  IO.println "replayed Edge2AdviceFit"
  replayFromImports `Edge2AdviceGroups
  IO.println "replayed Edge2AdviceGroups"
  replayFromImports `Edge2AdviceNumber
  IO.println "replayed Edge2AdviceNumber"
  replayFromImports `Edge2AdviceSmall
  IO.println "replayed Edge2AdviceSmall"
  replayFromImports `Edge2AdviceStatic
  IO.println "replayed Edge2AdviceStatic"
  replayFromImports `Edge2StairCoverage
  IO.println "replayed Edge2StairCoverage"
