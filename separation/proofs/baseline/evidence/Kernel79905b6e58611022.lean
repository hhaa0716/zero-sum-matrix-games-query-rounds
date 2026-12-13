import LeanChecker
open Lean
#eval do
  replayFromImports `V2Rule
  IO.println "replayed V2Rule"
  replayFromImports `V2Scale
  IO.println "replayed V2Scale"
  replayFromImports `V2Tail
  IO.println "replayed V2Tail"
  replayFromImports `V2Theorem
  IO.println "replayed V2Theorem"
  replayFromImports `V2Tree
  IO.println "replayed V2Tree"
  replayFromImports `WindowLower
  IO.println "replayed WindowLower"
  replayFromImports `WindowUpper
  IO.println "replayed WindowUpper"
