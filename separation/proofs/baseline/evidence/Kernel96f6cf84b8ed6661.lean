import LeanChecker
open Lean
#eval do
  replayFromImports `Z3Progress
  IO.println "replayed Z3Progress"
  replayFromImports `Z3Start
  IO.println "replayed Z3Start"
  replayFromImports `Z3Terminal
  IO.println "replayed Z3Terminal"
  replayFromImports `Z3Track
  IO.println "replayed Z3Track"
