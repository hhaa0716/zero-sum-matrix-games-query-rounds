import LeanChecker
open Lean
#eval do
  replayFromImports `G4Update
  IO.println "replayed G4Update"
  replayFromImports `G4Potential
  IO.println "replayed G4Potential"
  replayFromImports `G4Rate
  IO.println "replayed G4Rate"
  replayFromImports `G4Explore
  IO.println "replayed G4Explore"
  replayFromImports `G4Window
  IO.println "replayed G4Window"
  replayFromImports `G4RealModel
  IO.println "replayed G4RealModel"
  replayFromImports `G4Dirac
  IO.println "replayed G4Dirac"
  replayFromImports `G4Real
  IO.println "replayed G4Real"
