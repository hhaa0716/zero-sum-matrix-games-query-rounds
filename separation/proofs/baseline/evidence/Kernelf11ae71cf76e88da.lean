import LeanChecker
open Lean
#eval do
  replayFromImports `R5PublicUpper
  IO.println "replayed R5PublicUpper"
  replayFromImports `R5Regular
  IO.println "replayed R5Regular"
  replayFromImports `R5Rounds
  IO.println "replayed R5Rounds"
  replayFromImports `R5Scale
  IO.println "replayed R5Scale"
  replayFromImports `R5Second
  IO.println "replayed R5Second"
  replayFromImports `R5Space
  IO.println "replayed R5Space"
  replayFromImports `R5Strong
  IO.println "replayed R5Strong"
  replayFromImports `R5Theorem13
  IO.println "replayed R5Theorem13"
  replayFromImports `R5TheoremC
  IO.println "replayed R5TheoremC"
  replayFromImports `R5Tuner
  IO.println "replayed R5Tuner"
