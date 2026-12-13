import LeanChecker
open Lean
#eval do
  replayFromImports `Q5Pilot
  IO.println "replayed Q5Pilot"
  replayFromImports `Q5Plan
  IO.println "replayed Q5Plan"
  replayFromImports `Q5Quest
  IO.println "replayed Q5Quest"
  replayFromImports `Q5Review
  IO.println "replayed Q5Review"
  replayFromImports `Q5Risk
  IO.println "replayed Q5Risk"
  replayFromImports `Q5Run
  IO.println "replayed Q5Run"
  replayFromImports `Q5Seed
  IO.println "replayed Q5Seed"
  replayFromImports `Q5Single
  IO.println "replayed Q5Single"
  replayFromImports `Q5Size
  IO.println "replayed Q5Size"
  replayFromImports `Q5Stage
  IO.println "replayed Q5Stage"
