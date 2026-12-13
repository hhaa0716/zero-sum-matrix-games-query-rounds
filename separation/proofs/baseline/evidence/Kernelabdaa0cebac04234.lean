import LeanChecker
open Lean
#eval do
  replayFromImports `S4Finish
  IO.println "replayed S4Finish"
  replayFromImports `U3Base
  IO.println "replayed U3Base"
  replayFromImports `U3Choice
  IO.println "replayed U3Choice"
  replayFromImports `U3Det
  IO.println "replayed U3Det"
  replayFromImports `U3Moment
  IO.println "replayed U3Moment"
  replayFromImports `U3Ratio
  IO.println "replayed U3Ratio"
  replayFromImports `U3Span
  IO.println "replayed U3Span"
  replayFromImports `U3Trace
  IO.println "replayed U3Trace"
  replayFromImports `U3Unified
  IO.println "replayed U3Unified"
  replayFromImports `W4Base
  IO.println "replayed W4Base"
