import LeanChecker
open Lean
#eval do
  replayFromImports `Q5Terminal
  IO.println "replayed Q5Terminal"
  replayFromImports `Q5Test
  IO.println "replayed Q5Test"
  replayFromImports `R5Advance
  IO.println "replayed R5Advance"
  replayFromImports `R5Affine
  IO.println "replayed R5Affine"
  replayFromImports `R5Assemble
  IO.println "replayed R5Assemble"
  replayFromImports `R5Average
  IO.println "replayed R5Average"
  replayFromImports `R5Block
  IO.println "replayed R5Block"
  replayFromImports `R5Calendar
  IO.println "replayed R5Calendar"
  replayFromImports `R5Chain
  IO.println "replayed R5Chain"
  replayFromImports `R5Constant
  IO.println "replayed R5Constant"
