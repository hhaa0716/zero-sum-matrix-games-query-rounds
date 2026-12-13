import LeanChecker
open Lean
#eval do
  replayFromImports `Edge2BoundaryRates
  IO.println "replayed Edge2BoundaryRates"
  replayFromImports `Edge2BoundaryTerminal
  IO.println "replayed Edge2BoundaryTerminal"
  replayFromImports `Edge2BoundaryTree
  IO.println "replayed Edge2BoundaryTree"
  replayFromImports `G7General
  IO.println "replayed G7General"
  replayFromImports `G7Nash
  IO.println "replayed G7Nash"
  replayFromImports `H8Cross
  IO.println "replayed H8Cross"
  replayFromImports `H8Rows
  IO.println "replayed H8Rows"
