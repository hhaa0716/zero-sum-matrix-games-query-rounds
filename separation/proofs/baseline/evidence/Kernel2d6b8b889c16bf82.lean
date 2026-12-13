import LeanChecker
open Lean
#eval do
  replayFromImports `Edge2AdviceCoarse
  IO.println "replayed Edge2AdviceCoarse"
  replayFromImports `Edge2AdviceCoins
  IO.println "replayed Edge2AdviceCoins"
  replayFromImports `Edge2AdviceGadget
  IO.println "replayed Edge2AdviceGadget"
  replayFromImports `Edge2AdviceGeometry
  IO.println "replayed Edge2AdviceGeometry"
  replayFromImports `Edge2AdviceLayout
  IO.println "replayed Edge2AdviceLayout"
  replayFromImports `Edge2AdvicePromise
  IO.println "replayed Edge2AdvicePromise"
  replayFromImports `Edge2AdvicePush
  IO.println "replayed Edge2AdvicePush"
  replayFromImports `Edge2Balance
  IO.println "replayed Edge2Balance"
  replayFromImports `Edge2Base
  IO.println "replayed Edge2Base"
  replayFromImports `Edge2Coarse
  IO.println "replayed Edge2Coarse"
