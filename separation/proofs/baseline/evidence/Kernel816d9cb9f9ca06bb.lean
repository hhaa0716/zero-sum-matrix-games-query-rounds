import LeanChecker
open Lean
#eval do
  replayFromImports `Edge2StairPlan
  IO.println "replayed Edge2StairPlan"
  replayFromImports `Edge2StairRow
  IO.println "replayed Edge2StairRow"
  replayFromImports `Edge2StairTerminal
  IO.println "replayed Edge2StairTerminal"
