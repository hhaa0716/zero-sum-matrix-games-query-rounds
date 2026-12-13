import LeanChecker
open Lean
#eval do
  replayFromImports `Edge2StairDepth
  IO.println "replayed Edge2StairDepth"
  replayFromImports `Edge2StairFinite
  IO.println "replayed Edge2StairFinite"
  replayFromImports `Edge2StairNumeric
  IO.println "replayed Edge2StairNumeric"
  replayFromImports `Edge2StairRates
  IO.println "replayed Edge2StairRates"
  replayFromImports `Edge2StairTree
  IO.println "replayed Edge2StairTree"
