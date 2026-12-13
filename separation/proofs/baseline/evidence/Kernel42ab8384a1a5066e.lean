import LeanChecker
open Lean
#eval do
  replayFromImports `R5EvenLower
  IO.println "replayed R5EvenLower"
  replayFromImports `R5EvenZero
  IO.println "replayed R5EvenZero"
  replayFromImports `R5Every
  IO.println "replayed R5Every"
  replayFromImports `R5Models
  IO.println "replayed R5Models"
  replayFromImports `R5Stairs
  IO.println "replayed R5Stairs"
