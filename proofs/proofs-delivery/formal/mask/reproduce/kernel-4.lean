import LeanChecker
open Lean
#eval do
  let modules : List String := ["GapScalarMask", "GapScalarNative", "GapScalarTail", "GapScalarMoment", "GapScalarTailLaw", "GapScalarScale", "CertLowerMixture", "GapScalarTest", "GapScalarRisk", "GapScalarMain"]
  for m in modules do
    replayFromImports m.toName
    IO.println s!"checked {m}"
