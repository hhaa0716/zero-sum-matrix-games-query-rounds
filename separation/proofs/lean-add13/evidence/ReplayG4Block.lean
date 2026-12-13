import LeanChecker
open Lean
#eval do
  replayFromImports `G4Block
  IO.println "replayed G4Block"
  replayFromImports `G4Cost
  IO.println "replayed G4Cost"
  replayFromImports `G4Confidence
  IO.println "replayed G4Confidence"
  replayFromImports `G4ExactTape
  IO.println "replayed G4ExactTape"
  replayFromImports `G4Exact
  IO.println "replayed G4Exact"
  replayFromImports `G4ExactScale
  IO.println "replayed G4ExactScale"
  replayFromImports `G4Lower
  IO.println "replayed G4Lower"
  replayFromImports `G4Average
  IO.println "replayed G4Average"
