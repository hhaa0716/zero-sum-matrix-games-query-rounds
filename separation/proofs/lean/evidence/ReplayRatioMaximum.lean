import LeanChecker
open Lean
#eval do
  replayFromImports `RatioMaximum
  IO.println "replayed RatioMaximum"
  replayFromImports `BaseT
  IO.println "replayed BaseT"
  replayFromImports `PriDefs
  IO.println "replayed PriDefs"
  replayFromImports `ChargeMoment
  IO.println "replayed ChargeMoment"
  replayFromImports `CutScalar
  IO.println "replayed CutScalar"
  replayFromImports `HybBase
  IO.println "replayed HybBase"
  replayFromImports `ChargeStop
  IO.println "replayed ChargeStop"
  replayFromImports `HellBasic
  IO.println "replayed HellBasic"
