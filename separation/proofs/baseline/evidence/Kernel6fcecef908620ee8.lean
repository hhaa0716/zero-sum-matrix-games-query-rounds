import LeanChecker
open Lean
#eval do
  replayFromImports `Q5Hybrid
  IO.println "replayed Q5Hybrid"
  replayFromImports `Q5Ledger
  IO.println "replayed Q5Ledger"
  replayFromImports `Q5Line
  IO.println "replayed Q5Line"
  replayFromImports `Q5Link
  IO.println "replayed Q5Link"
  replayFromImports `Q5Meter
  IO.println "replayed Q5Meter"
  replayFromImports `Q5Moments
  IO.println "replayed Q5Moments"
  replayFromImports `Q5On
  IO.println "replayed Q5On"
  replayFromImports `Q5Oracle
  IO.println "replayed Q5Oracle"
  replayFromImports `Q5Past
  IO.println "replayed Q5Past"
  replayFromImports `Q5Path
  IO.println "replayed Q5Path"
