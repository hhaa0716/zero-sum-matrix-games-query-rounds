import LeanChecker
open Lean
#eval do
  replayFromImports `HellInc
  IO.println "replayed HellInc"
  replayFromImports `HellLeafBase
  IO.println "replayed HellLeafBase"
  replayFromImports `HellReads
  IO.println "replayed HellReads"
  replayFromImports `ChargeAvg
  IO.println "replayed ChargeAvg"
  replayFromImports `ChargeScalar
  IO.println "replayed ChargeScalar"
  replayFromImports `HellWeight
  IO.println "replayed HellWeight"
  replayFromImports `ChargeMain
  IO.println "replayed ChargeMain"
  replayFromImports `CutPoly
  IO.println "replayed CutPoly"
