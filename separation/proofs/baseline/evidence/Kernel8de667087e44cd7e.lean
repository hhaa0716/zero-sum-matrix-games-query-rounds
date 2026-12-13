import LeanChecker
open Lean
#eval do
  replayFromImports `Endpoint
  IO.println "replayed Endpoint"
  replayFromImports `GridFirst
  IO.println "replayed GridFirst"
  replayFromImports `Mixture
  IO.println "replayed Mixture"
  replayFromImports `OneRow
  IO.println "replayed OneRow"
  replayFromImports `Policy
  IO.println "replayed Policy"
  replayFromImports `Records
  IO.println "replayed Records"
  replayFromImports `RoundTheorems
  IO.println "replayed RoundTheorems"
  replayFromImports `T4Budget
  IO.println "replayed T4Budget"
  replayFromImports `T4Causal
  IO.println "replayed T4Causal"
  replayFromImports `T4Draw
  IO.println "replayed T4Draw"
