import LeanChecker
open Lean
#eval do
  replayFromImports `J5Assemble
  IO.println "replayed J5Assemble"
  replayFromImports `J5Bayes
  IO.println "replayed J5Bayes"
  replayFromImports `J5Bellman
  IO.println "replayed J5Bellman"
  replayFromImports `J5Board
  IO.println "replayed J5Board"
  replayFromImports `J5Center
  IO.println "replayed J5Center"
  replayFromImports `J5Challenge
  IO.println "replayed J5Challenge"
  replayFromImports `J5Concentration
  IO.println "replayed J5Concentration"
  replayFromImports `J5Contract
  IO.println "replayed J5Contract"
  replayFromImports `J5Decision
  IO.println "replayed J5Decision"
  replayFromImports `J5Diffuse
  IO.println "replayed J5Diffuse"
