import LeanChecker
open Lean
#eval do
  replayFromImports `W4Extract
  IO.println "replayed W4Extract"
  replayFromImports `W4Finite
  IO.println "replayed W4Finite"
  replayFromImports `W4Main
  IO.println "replayed W4Main"
  replayFromImports `W4Need
  IO.println "replayed W4Need"
  replayFromImports `W4Paper
  IO.println "replayed W4Paper"
