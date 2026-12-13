import LeanChecker
open Lean
#eval do
  replayFromImports `R5Charges
  IO.println "replayed R5Charges"
  replayFromImports `R5Contrast
  IO.println "replayed R5Contrast"
  replayFromImports `R5Cross
  IO.println "replayed R5Cross"
  replayFromImports `R5Curve
  IO.println "replayed R5Curve"
  replayFromImports `R5Cylinder
  IO.println "replayed R5Cylinder"
  replayFromImports `R5Deep
  IO.println "replayed R5Deep"
  replayFromImports `R5Depth
  IO.println "replayed R5Depth"
  replayFromImports `R5Draw
  IO.println "replayed R5Draw"
  replayFromImports `R5Expose
  IO.println "replayed R5Expose"
  replayFromImports `R5Fit
  IO.println "replayed R5Fit"
