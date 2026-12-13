import LeanChecker
open Lean
#eval do
  replayFromImports `J5Compute
  IO.println "replayed J5Compute"
  replayFromImports `J5Costs
  IO.println "replayed J5Costs"
  replayFromImports `J5Interactive
  IO.println "replayed J5Interactive"
  replayFromImports `J5Lemma
  IO.println "replayed J5Lemma"
  replayFromImports `J5Memory
  IO.println "replayed J5Memory"
  replayFromImports `J5Playback
  IO.println "replayed J5Playback"
  replayFromImports `J5Send
  IO.println "replayed J5Send"
  replayFromImports `M5OCascade
  IO.println "replayed M5OCascade"
  replayFromImports `M5OCharge
  IO.println "replayed M5OCharge"
  replayFromImports `M5OSeed
  IO.println "replayed M5OSeed"
