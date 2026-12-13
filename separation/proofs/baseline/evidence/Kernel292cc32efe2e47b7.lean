import LeanChecker
open Lean
#eval do
  replayFromImports `Q5Channel
  IO.println "replayed Q5Channel"
  replayFromImports `Q5Charge
  IO.println "replayed Q5Charge"
  replayFromImports `Q5Check
  IO.println "replayed Q5Check"
  replayFromImports `Q5Comparator
  IO.println "replayed Q5Comparator"
  replayFromImports `Q5Decode
  IO.println "replayed Q5Decode"
  replayFromImports `Q5Design
  IO.println "replayed Q5Design"
  replayFromImports `Q5Eleven
  IO.println "replayed Q5Eleven"
  replayFromImports `Q5Fit
  IO.println "replayed Q5Fit"
  replayFromImports `Q5Flow
  IO.println "replayed Q5Flow"
  replayFromImports `Q5General
  IO.println "replayed Q5General"
