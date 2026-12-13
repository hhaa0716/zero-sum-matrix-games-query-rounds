import LeanChecker
open Lean
#eval do
  replayFromImports `G2Exist
  IO.println "replayed G2Exist"
  replayFromImports `G2CCE
  IO.println "replayed G2CCE"
  replayFromImports `G2Count
  IO.println "replayed G2Count"
  replayFromImports `G2Upper
  IO.println "replayed G2Upper"
  replayFromImports `G2Model
  IO.println "replayed G2Model"
  replayFromImports `G2Threshold
  IO.println "replayed G2Threshold"
  replayFromImports `G4ExactModel
  IO.println "replayed G4ExactModel"
  replayFromImports `G4Sign
  IO.println "replayed G4Sign"
