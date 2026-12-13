import LeanChecker
open Lean
#eval do
  replayFromImports `SharpExtend
  IO.println "replayed SharpExtend"
  replayFromImports `SharpCost
  IO.println "replayed SharpCost"
  replayFromImports `SpareScale
  IO.println "replayed SpareScale"
  replayFromImports `VSepClip
  IO.println "replayed VSepClip"
  replayFromImports `VSepEntropy
  IO.println "replayed VSepEntropy"
  replayFromImports `VSepBase
  IO.println "replayed VSepBase"
  replayFromImports `VSepMeasure
  IO.println "replayed VSepMeasure"
  replayFromImports `VSepScale
  IO.println "replayed VSepScale"
