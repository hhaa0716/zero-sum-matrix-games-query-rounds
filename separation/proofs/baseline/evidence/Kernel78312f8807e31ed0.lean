import LeanChecker
open Lean
#eval do
  replayFromImports `W4Unified
  IO.println "replayed W4Unified"
  replayFromImports `W4Walk
  IO.println "replayed W4Walk"
