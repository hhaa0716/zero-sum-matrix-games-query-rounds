import LeanChecker
open Lean
#eval do
  replayFromImports `ParamA
  IO.println "replayed ParamA"
  replayFromImports `PriNear
  IO.println "replayed PriNear"
  replayFromImports `PriCap
  IO.println "replayed PriCap"
  replayFromImports `PriDivision
  IO.println "replayed PriDivision"
  replayFromImports `PriRaw
  IO.println "replayed PriRaw"
  replayFromImports `PriShrink
  IO.println "replayed PriShrink"
  replayFromImports `PriSigns
  IO.println "replayed PriSigns"
  replayFromImports `PriComplete
  IO.println "replayed PriComplete"
