import LeanChecker
open Lean
#eval do
  replayFromImports `J5Net
  IO.println "replayed J5Net"
  replayFromImports `J5Node
  IO.println "replayed J5Node"
  replayFromImports `J5Orient
  IO.println "replayed J5Orient"
  replayFromImports `J5Paired
  IO.println "replayed J5Paired"
  replayFromImports `J5Phase
  IO.println "replayed J5Phase"
  replayFromImports `J5Potential
  IO.println "replayed J5Potential"
  replayFromImports `J5Rad
  IO.println "replayed J5Rad"
  replayFromImports `J5Scale
  IO.println "replayed J5Scale"
  replayFromImports `J5Separate
  IO.println "replayed J5Separate"
  replayFromImports `J5Size
  IO.println "replayed J5Size"
