import LeanChecker
open Lean
#eval do
  replayFromImports `G4Public
  IO.println "replayed G4Public"
  replayFromImports `G4Result
  IO.println "replayed G4Result"
  replayFromImports `Printed20
  IO.println "replayed Printed20"
  replayFromImports `RationalLaw
  IO.println "replayed RationalLaw"
  replayFromImports `Rational8
  IO.println "replayed Rational8"
