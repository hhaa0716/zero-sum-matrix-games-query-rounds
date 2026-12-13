import LeanChecker
open Lean
#eval do
  replayFromImports `W4Data
  IO.println "replayed W4Data"
  replayFromImports `W4Lottery
  IO.println "replayed W4Lottery"
  replayFromImports `W4Span
  IO.println "replayed W4Span"
  replayFromImports `Z3Bill
  IO.println "replayed Z3Bill"
  replayFromImports `Z3Cap
  IO.println "replayed Z3Cap"
  replayFromImports `Z3Data
  IO.println "replayed Z3Data"
  replayFromImports `Z3Facts
  IO.println "replayed Z3Facts"
  replayFromImports `Z3Main
  IO.println "replayed Z3Main"
  replayFromImports `Z3Moment
  IO.println "replayed Z3Moment"
  replayFromImports `Z3Play
  IO.println "replayed Z3Play"
