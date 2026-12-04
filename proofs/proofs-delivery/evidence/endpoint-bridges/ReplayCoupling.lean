import LeanChecker
open Lean
#eval do
  replayFromImports `Endpoint14.Coupling
  IO.println "replayed Endpoint14.Coupling"
