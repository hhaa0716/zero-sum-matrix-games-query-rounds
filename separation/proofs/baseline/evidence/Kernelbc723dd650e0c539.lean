import LeanChecker
open Lean
#eval do
  replayFromImports `T4Dual
  IO.println "replayed T4Dual"
  replayFromImports `T4Ghost
  IO.println "replayed T4Ghost"
  replayFromImports `T4Measure
  IO.println "replayed T4Measure"
  replayFromImports `T4Pair
  IO.println "replayed T4Pair"
  replayFromImports `T4Step
  IO.println "replayed T4Step"
  replayFromImports `T4Success
  IO.println "replayed T4Success"
  replayFromImports `T4Tape
  IO.println "replayed T4Tape"
  replayFromImports `T4Upper
  IO.println "replayed T4Upper"
  replayFromImports `TapeTest
  IO.println "replayed TapeTest"
  replayFromImports `V2Compiler
  IO.println "replayed V2Compiler"
