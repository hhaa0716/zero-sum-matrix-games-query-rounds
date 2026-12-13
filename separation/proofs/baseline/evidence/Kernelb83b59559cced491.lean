import LeanChecker
open Lean
#eval do
  replayFromImports `V9Weak
  IO.println "replayed V9Weak"
