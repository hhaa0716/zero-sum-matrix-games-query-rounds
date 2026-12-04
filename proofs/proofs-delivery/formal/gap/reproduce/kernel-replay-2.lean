import LeanChecker
open Lean
#eval do
  let modules : List String := ["GapInterCost", "GapRadBoost", "GapRadDeviation", "GapEntropyPath", "GapTierSum", "GapThresholdTransfer", "GapTierTransfer", "GapEndLowerMain", "GapEndRead", "GapEndBudget", "GapEndModel", "GapRationalSupport"]
  for m in modules do
    replayFromImports m.toName
    IO.println s!"checked {m}"
