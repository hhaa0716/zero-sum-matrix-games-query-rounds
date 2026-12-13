import LeanChecker
open Lean
#eval do
  replayFromImports `Edge2Shatter
  IO.println "replayed Edge2Shatter"
  replayFromImports `Edge2Smooth
  IO.println "replayed Edge2Smooth"
  replayFromImports `Edge2SmoothLaw
  IO.println "replayed Edge2SmoothLaw"
  replayFromImports `Edge2Spread
  IO.println "replayed Edge2Spread"
  replayFromImports `Edge2Static
  IO.println "replayed Edge2Static"
  replayFromImports `Edge2Tail
  IO.println "replayed Edge2Tail"
  replayFromImports `Edge2Terminal
  IO.println "replayed Edge2Terminal"
  replayFromImports `Edge2Tilt
  IO.println "replayed Edge2Tilt"
  replayFromImports `Edge2Tree
  IO.println "replayed Edge2Tree"
  replayFromImports `Edge2Uniform
  IO.println "replayed Edge2Uniform"
