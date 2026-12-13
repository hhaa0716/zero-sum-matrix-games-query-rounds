import LeanChecker
open Lean
#eval do
  replayFromImports `M5Open
  IO.println "replayed M5Open"
  replayFromImports `M5OpenSeven
  IO.println "replayed M5OpenSeven"
  replayFromImports `M5Tickets
  IO.println "replayed M5Tickets"
  replayFromImports `Q5Dyadic
  IO.println "replayed Q5Dyadic"
  replayFromImports `Q5Slots
  IO.println "replayed Q5Slots"
  replayFromImports `Q5TableLog
  IO.println "replayed Q5TableLog"
  replayFromImports `Q5TableOne
  IO.println "replayed Q5TableOne"
  replayFromImports `Q5TablePower
  IO.println "replayed Q5TablePower"
  replayFromImports `Q5TableRoot
  IO.println "replayed Q5TableRoot"
  replayFromImports `Q5Tax
  IO.println "replayed Q5Tax"
