import LeanChecker
open Lean
#eval do
  replayFromImports `M5Frame
  IO.println "replayed M5Frame"
  replayFromImports `M5Interface
  IO.println "replayed M5Interface"
  replayFromImports `M5Ladder
  IO.println "replayed M5Ladder"
  replayFromImports `M5Move
  IO.println "replayed M5Move"
  replayFromImports `M5Numbers
  IO.println "replayed M5Numbers"
  replayFromImports `M5Pair
  IO.println "replayed M5Pair"
  replayFromImports `M5Probe
  IO.println "replayed M5Probe"
  replayFromImports `M5Proposal
  IO.println "replayed M5Proposal"
  replayFromImports `M5Real
  IO.println "replayed M5Real"
  replayFromImports `M5Scale
  IO.println "replayed M5Scale"
