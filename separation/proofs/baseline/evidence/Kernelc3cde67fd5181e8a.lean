import LeanChecker
open Lean
#eval do
  replayFromImports `J5Actor
  IO.println "replayed J5Actor"
  replayFromImports `J5Credit
  IO.println "replayed J5Credit"
  replayFromImports `J5Direct
  IO.println "replayed J5Direct"
  replayFromImports `J5Execute
  IO.println "replayed J5Execute"
  replayFromImports `J5Protect
  IO.println "replayed J5Protect"
  replayFromImports `J5Ready
  IO.println "replayed J5Ready"
  replayFromImports `J5Realize
  IO.println "replayed J5Realize"
  replayFromImports `J5Rename
  IO.println "replayed J5Rename"
  replayFromImports `J5Seed
  IO.println "replayed J5Seed"
  replayFromImports `J5Service
  IO.println "replayed J5Service"
