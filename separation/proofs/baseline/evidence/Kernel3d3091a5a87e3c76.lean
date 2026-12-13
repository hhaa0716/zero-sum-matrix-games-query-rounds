import LeanChecker
open Lean
#eval do
  replayFromImports `R5Zero
  IO.println "replayed R5Zero"
  replayFromImports `R5Zone
  IO.println "replayed R5Zone"
