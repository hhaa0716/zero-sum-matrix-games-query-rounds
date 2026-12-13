import LeanChecker
open Lean
#eval do
  replayFromImports `W4Complete
  IO.println "replayed W4Complete"
  replayFromImports `W4Linear
  IO.println "replayed W4Linear"
