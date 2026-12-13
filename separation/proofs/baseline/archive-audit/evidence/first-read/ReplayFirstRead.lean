import LeanChecker
open Lean
#eval do
  replayFromImports `FirstReadNormalForm
  IO.println "replayed FirstReadNormalForm"
