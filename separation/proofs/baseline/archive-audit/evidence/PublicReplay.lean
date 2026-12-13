import LeanChecker
open Lean
#eval do
  replayFromImports `FrontAllPrecision
  IO.println "replayed FrontAllPrecision"
  replayFromImports `FrontBitAllPrecision
  IO.println "replayed FrontBitAllPrecision"
  replayFromImports `FrontPointwise
  IO.println "replayed FrontPointwise"
  replayFromImports `FrontBitDeadlineCost
  IO.println "replayed FrontBitDeadlineCost"
  replayFromImports `WholeWindow
  IO.println "replayed WholeWindow"
  replayFromImports `WindowLimitAll
  IO.println "replayed WindowLimitAll"
  replayFromImports `SingleLog.ScannerMain
  IO.println "replayed SingleLog.ScannerMain"
  replayFromImports `SingleLog.ZeroBranchPublic
  IO.println "replayed SingleLog.ZeroBranchPublic"
  replayFromImports `TightWholeWindow
  IO.println "replayed TightWholeWindow"
  replayFromImports `FirstReadNormalForm
  IO.println "replayed FirstReadNormalForm"
