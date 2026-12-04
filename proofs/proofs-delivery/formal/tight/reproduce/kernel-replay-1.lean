import LeanChecker
open Lean
#eval do
  let modules : List String := ["TightMWBasic", "TightBinaryModel", "TightCross", "TightBlock", "TightOuter", "TightFlat", "TightPoolPair", "TightMWPotential", "TightMWMarkov", "TightProbability", "TightParams", "TightParamBounds", "TightTails", "TightBudgetLower", "TightValueMain", "TightPrefixSearch", "TightLineRule", "TightSmallOracle", "TightFamilyValue", "TightSparsePolicy", "TightFamilySparseRun", "TightFamilyLargeRun", "TightLargeBinaryCost"]
  for m in modules do
    replayFromImports m.toName
    IO.println s!"checked {m}"
