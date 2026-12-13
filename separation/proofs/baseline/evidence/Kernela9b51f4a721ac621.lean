import LeanChecker
open Lean
#eval do
  replayFromImports `R5Outer
  IO.println "replayed R5Outer"
  replayFromImports `R5Param
  IO.println "replayed R5Param"
  replayFromImports `R5Path
  IO.println "replayed R5Path"
  replayFromImports `R5Plant
  IO.println "replayed R5Plant"
  replayFromImports `R5PriceSq
  IO.println "replayed R5PriceSq"
  replayFromImports `R5Product
  IO.println "replayed R5Product"
  replayFromImports `R5Public
  IO.println "replayed R5Public"
  replayFromImports `R5PublicA
  IO.println "replayed R5PublicA"
  replayFromImports `R5PublicLower
  IO.println "replayed R5PublicLower"
  replayFromImports `R5PublicModel
  IO.println "replayed R5PublicModel"
