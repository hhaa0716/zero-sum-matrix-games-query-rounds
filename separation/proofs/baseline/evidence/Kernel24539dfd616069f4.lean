import LeanChecker
open Lean
#eval do
  replayFromImports `Edge2CoarseSpread
  IO.println "replayed Edge2CoarseSpread"
  replayFromImports `Edge2CoarseTerminal
  IO.println "replayed Edge2CoarseTerminal"
  replayFromImports `Edge2CoarseTree
  IO.println "replayed Edge2CoarseTree"
  replayFromImports `Edge2Coins
  IO.println "replayed Edge2Coins"
  replayFromImports `Edge2Column
  IO.println "replayed Edge2Column"
  replayFromImports `Edge2Compile
  IO.println "replayed Edge2Compile"
  replayFromImports `Edge2Counts
  IO.println "replayed Edge2Counts"
  replayFromImports `Edge2Escape
  IO.println "replayed Edge2Escape"
  replayFromImports `Edge2Fair
  IO.println "replayed Edge2Fair"
  replayFromImports `Edge2Few
  IO.println "replayed Edge2Few"
