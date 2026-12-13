import LeanChecker
open Lean
#eval do
  replayFromImports `RatioOnline
  IO.println "replayed RatioOnline"
  replayFromImports `RatioSuccess
  IO.println "replayed RatioSuccess"
  replayFromImports `RatioCompile
  IO.println "replayed RatioCompile"
  replayFromImports `RatioDice
  IO.println "replayed RatioDice"
  replayFromImports `RatioLaw
  IO.println "replayed RatioLaw"
  replayFromImports `RatioLists
  IO.println "replayed RatioLists"
  replayFromImports `RatioTheorem8
  IO.println "replayed RatioTheorem8"
  replayFromImports `RatioCore
  IO.println "replayed RatioCore"
