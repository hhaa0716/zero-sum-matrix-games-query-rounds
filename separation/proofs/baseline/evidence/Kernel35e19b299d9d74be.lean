import LeanChecker
open Lean
#eval do
  replayFromImports `M5Designated
  IO.println "replayed M5Designated"
  replayFromImports `M5Dyadic
  IO.println "replayed M5Dyadic"
  replayFromImports `M5Eleven
  IO.println "replayed M5Eleven"
  replayFromImports `M5Energy
  IO.println "replayed M5Energy"
  replayFromImports `M5Expenses
  IO.println "replayed M5Expenses"
  replayFromImports `M5Filtration
  IO.println "replayed M5Filtration"
  replayFromImports `M5Formula
  IO.println "replayed M5Formula"
  replayFromImports `M5Init
  IO.println "replayed M5Init"
  replayFromImports `M5Pool
  IO.println "replayed M5Pool"
  replayFromImports `M5Raw
  IO.println "replayed M5Raw"
