import LeanChecker
open Lean
#eval do
  replayFromImports `S4Append
  IO.println "replayed S4Append"
  replayFromImports `S4Fibre
  IO.println "replayed S4Fibre"
  replayFromImports `S4Start
  IO.println "replayed S4Start"
  replayFromImports `W4Accept
  IO.println "replayed W4Accept"
  replayFromImports `W4BlockSize
  IO.println "replayed W4BlockSize"
  replayFromImports `W4Choice
  IO.println "replayed W4Choice"
  replayFromImports `W4Frame
  IO.println "replayed W4Frame"
  replayFromImports `W4Growth
  IO.println "replayed W4Growth"
  replayFromImports `W4Loss
  IO.println "replayed W4Loss"
  replayFromImports `W4See
  IO.println "replayed W4See"
