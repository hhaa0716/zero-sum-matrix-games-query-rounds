import LeanChecker
open Lean
#eval do
  replayFromImports `Bayes
  IO.println "replayed Bayes"
  replayFromImports `C5Full
  IO.println "replayed C5Full"
  replayFromImports `C5Stop
  IO.println "replayed C5Stop"
  replayFromImports `Certified
  IO.println "replayed Certified"
  replayFromImports `ComplexBound
  IO.println "replayed ComplexBound"
  replayFromImports `Curve
  IO.println "replayed Curve"
  replayFromImports `DecisionAudit
  IO.println "replayed DecisionAudit"
  replayFromImports `DepthOne
  IO.println "replayed DepthOne"
  replayFromImports `E3Advice
  IO.println "replayed E3Advice"
  replayFromImports `E3Cost
  IO.println "replayed E3Cost"
