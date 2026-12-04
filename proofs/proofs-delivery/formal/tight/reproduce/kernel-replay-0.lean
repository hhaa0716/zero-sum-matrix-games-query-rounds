import LeanChecker
open Lean
#eval do
  let modules : List String := ["TightCompression", "TightMWReadout", "TightPool", "TightState", "TightWeights", "TightImplemented", "TightPoolLaw", "TightTape", "TightMWScalar", "TightMWIdeal", "TightActualBinary", "TightGeometric", "TightGeneralParams", "TightFullTable", "TightValueBounds", "TightPrefixRead", "TightNativeProbe", "TightTerminalRead", "TightPrefixCost", "TightBatchMachine", "TightFamilyCertificate", "TightBinaryReader", "TightPublicFamily"]
  for m in modules do
    replayFromImports m.toName
    IO.println s!"checked {m}"
