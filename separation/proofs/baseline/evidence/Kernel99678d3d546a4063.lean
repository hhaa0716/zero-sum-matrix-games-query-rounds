import LeanChecker
open Lean
#eval do
  replayFromImports `E3Full
  IO.println "replayed E3Full"
  replayFromImports `E3Growth
  IO.println "replayed E3Growth"
  replayFromImports `E3Large
  IO.println "replayed E3Large"
  replayFromImports `E3Main
  IO.println "replayed E3Main"
  replayFromImports `E3Numeric
  IO.println "replayed E3Numeric"
  replayFromImports `E3Paper
  IO.println "replayed E3Paper"
  replayFromImports `E3Resize
  IO.println "replayed E3Resize"
  replayFromImports `E3Spread
  IO.println "replayed E3Spread"
  replayFromImports `Edge2AdviceBoard
  IO.println "replayed Edge2AdviceBoard"
  replayFromImports `Edge2AdviceCap
  IO.println "replayed Edge2AdviceCap"
