import LeanChecker
open Lean
#eval do
  replayFromImports `J5Tree
  IO.println "replayed J5Tree"
  replayFromImports `J5TreeCommon
  IO.println "replayed J5TreeCommon"
  replayFromImports `J5TreeRisk
  IO.println "replayed J5TreeRisk"
  replayFromImports `M5Book
  IO.println "replayed M5Book"
  replayFromImports `M5Bound
  IO.println "replayed M5Bound"
  replayFromImports `M5Cap
  IO.println "replayed M5Cap"
  replayFromImports `M5Common
  IO.println "replayed M5Common"
  replayFromImports `M5Compile
  IO.println "replayed M5Compile"
  replayFromImports `M5Cut
  IO.println "replayed M5Cut"
  replayFromImports `M5Decode
  IO.println "replayed M5Decode"
