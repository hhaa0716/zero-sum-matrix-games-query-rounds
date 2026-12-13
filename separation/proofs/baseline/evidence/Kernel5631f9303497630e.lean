import LeanChecker
open Lean
#eval do
  replayFromImports `Q5Amplify
  IO.println "replayed Q5Amplify"
  replayFromImports `Q5Boundary
  IO.println "replayed Q5Boundary"
  replayFromImports `Q5Bounds
  IO.println "replayed Q5Bounds"
  replayFromImports `Q5Budget
  IO.println "replayed Q5Budget"
  replayFromImports `Q5CReview
  IO.println "replayed Q5CReview"
  replayFromImports `Q5Chain
  IO.println "replayed Q5Chain"
  replayFromImports `Q5Cycle
  IO.println "replayed Q5Cycle"
  replayFromImports `Q5Delay
  IO.println "replayed Q5Delay"
  replayFromImports `Q5Fresh
  IO.println "replayed Q5Fresh"
  replayFromImports `Q5Law
  IO.println "replayed Q5Law"
