import LeanChecker
open Lean
#eval do
  let modules : List String := ["NeedleOptimal", "GapCertGap", "GapCertSampling", "GapCertQueries", "GapCertAccuracy", "GapCertActual", "GapCertMain", "GapCertCount", "GapScalarBoard", "GapScalarSquare"]
  for m in modules do
    replayFromImports m.toName
    IO.println s!"checked {m}"
