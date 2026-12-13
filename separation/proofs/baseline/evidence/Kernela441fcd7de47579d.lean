import LeanChecker
open Lean
#eval do
  replayFromImports `R5Diagonal
  IO.println "replayed R5Diagonal"
  replayFromImports `R5Diverge
  IO.println "replayed R5Diverge"
  replayFromImports `R5Exclusion
  IO.println "replayed R5Exclusion"
  replayFromImports `R5Join
  IO.println "replayed R5Join"
  replayFromImports `R5Lambda
  IO.println "replayed R5Lambda"
  replayFromImports `R5LogPrices
  IO.println "replayed R5LogPrices"
  replayFromImports `R5Margins
  IO.println "replayed R5Margins"
  replayFromImports `R5Minimum
  IO.println "replayed R5Minimum"
  replayFromImports `R5Numerics
  IO.println "replayed R5Numerics"
  replayFromImports `R5Order
  IO.println "replayed R5Order"
