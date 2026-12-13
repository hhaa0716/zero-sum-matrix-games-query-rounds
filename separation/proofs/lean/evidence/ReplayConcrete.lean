import LeanChecker
open Lean
#eval do
  replayFromImports `Concrete
  IO.println "replayed Concrete"
