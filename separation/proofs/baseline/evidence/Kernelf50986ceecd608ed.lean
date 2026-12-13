import LeanChecker
open Lean
#eval do
  replayFromImports `J5Slice
  IO.println "replayed J5Slice"
  replayFromImports `J5State
  IO.println "replayed J5State"
  replayFromImports `J5Test
  IO.println "replayed J5Test"
  replayFromImports `J5Tilt
  IO.println "replayed J5Tilt"
  replayFromImports `J5TiltLaw
  IO.println "replayed J5TiltLaw"
  replayFromImports `J5Uniform
  IO.println "replayed J5Uniform"
  replayFromImports `J5Walsh
  IO.println "replayed J5Walsh"
  replayFromImports `J5Wide
  IO.println "replayed J5Wide"
  replayFromImports `M5Asymptotic
  IO.println "replayed M5Asymptotic"
  replayFromImports `M5Blocks
  IO.println "replayed M5Blocks"
