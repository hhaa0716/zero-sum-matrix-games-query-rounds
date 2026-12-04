import LeanChecker
open Lean
#eval do
  replayFromImports `Endpoint14.ParameterBridge
  IO.println "replayed Endpoint14.ParameterBridge"
