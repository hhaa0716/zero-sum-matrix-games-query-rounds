import LeanChecker
open Lean
#eval do
  replayFromImports `ZeroOriginalModel
  IO.println "Kernel replay passed for ZeroOriginalModel."