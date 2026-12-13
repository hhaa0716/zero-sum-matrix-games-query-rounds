import Lean
import G2Threshold
import G4Result
import M5TheoremOne
import M5Round
import R5Advice
import M5Budget
import R5Product
import E3Paper
import J5Edge
import J5Complete
import J5Terminal
import M5Six
import M5OpenSeven
import M5Open
import M5Seven
import RatioTheorem8
import Rational8
import M5LP
import Q5Regret
import Q5Law
import V2Theorem
import M5Eleven
import Q5Bounds
import R5Theorem13
import R5Stairs
import M5Staircase
import Edge2BoundaryOptimum
import Q5Sixteen
import B6End
import M5Real
import J5Exceptional
import J5Hull
import Printed20
import Q5Dyadic
import M5Dyadic
import Q5Slots
import M5Slots
import Concrete

/-! Headline audit and transitive proof-dependency tests. -/
#print Review.Manuscript.FiniteLaw.RationalTape
#check Review.Manuscript.FiniteLaw.preserve
#print axioms Review.Manuscript.FiniteLaw.preserve
-- 1 thm:main
#check Review.Manuscript.theoremOne
#print axioms Review.Manuscript.theoremOne
-- A thm:curve
#check Review.Manuscript.theoremA
#print axioms Review.Manuscript.theoremA
#check PublicRounds.theoremA_balanced
#print axioms PublicRounds.theoremA_balanced
-- B thm:window
#check Review.Manuscript.theoremB
#print axioms Review.Manuscript.theoremB
#check Review.Manuscript.uniform_limit
#print axioms Review.Manuscript.uniform_limit
-- C thm:bridge
#check Review.Manuscript.theoremC
#print axioms Review.Manuscript.theoremC
#check RoundBudget.theoremC
#print axioms RoundBudget.theoremC
-- 2 thm:edge
#check RangeProof.precise
#print axioms RangeProof.precise
-- 3 lem:edge-value
#check Edge2.Exact.lemma3
#print axioms Edge2.Exact.lemma3
-- 4 lem:edge-spread
#check Edge2.Exact.lemma4
#print axioms Edge2.Exact.lemma4
-- 5 lem:engine
#check Review.Engine.Paired.Controller.lemma5
#print axioms Review.Engine.Paired.Controller.lemma5
#check Review.Engine.Paired.Controller.finish
#print axioms Review.Engine.Paired.Controller.finish
-- 6 thm:screen
#check Review.Scan.theorem6
#print axioms Review.Scan.theorem6
#check Review.Scan.vanishing
#print axioms Review.Scan.vanishing
-- 7 lem:designated
#check Review.Scan.OpenRule.lemma7_open
#print axioms Review.Scan.OpenRule.lemma7_open
#check Review.Scan.OpenRule.bills
#print axioms Review.Scan.OpenRule.bills
#check Review.Scan.lemma7
#print axioms Review.Scan.lemma7
#check Review.Scan.fraction_zero
#print axioms Review.Scan.fraction_zero
#check Review.Scan.OpenRule.failure_zero
#print axioms Review.Scan.OpenRule.failure_zero
-- 8 thm:critical
#check Review.Manuscript.Direct.theorem8
#print axioms Review.Manuscript.Direct.theorem8
#check Review.Manuscript.FiniteLaw.theorem8
#print axioms Review.Manuscript.FiniteLaw.theorem8
#check Review.PaperOnline.LP.feasible
#print axioms Review.PaperOnline.LP.feasible
#check Review.PaperOnline.LP.works
#print axioms Review.PaperOnline.LP.works
#check Review.PaperOnline.LP.dimensions
#print axioms Review.PaperOnline.LP.dimensions
-- 9 lem:critical-online
#check Review.PaperOnline.lemma9
#print axioms Review.PaperOnline.lemma9
#check Review.PaperOnline.lemma9_conditional
#print axioms Review.PaperOnline.lemma9_conditional
-- 10 thm:vm
#check Matched.value_lower
#print axioms Matched.value_lower
#check Matched.paper_lower
#print axioms Matched.paper_lower
-- 11 thm:pilot
#check Review.Fine.theorem11
#print axioms Review.Fine.theorem11
-- 12 lem:hybrid
#check Review.rational12
#print axioms Review.rational12
-- 13 thm:rounds
#check Review.Manuscript.theorem13
#print axioms Review.Manuscript.theorem13
#check RoundBudget.theorem13
#print axioms RoundBudget.theorem13
-- 14 thm:stairs
#check RoundBudget.theorem14_complete
#print axioms RoundBudget.theorem14_complete
#check Review.Stair.theorem14
#print axioms Review.Stair.theorem14
#check Review.Stair.theorem14_boundary
#print axioms Review.Stair.theorem14_boundary
-- 15 prop:boundary
#check Edge2.Coarse.Stair.Boundary.critical
#print axioms Edge2.Coarse.Stair.Boundary.critical
-- 16 thm:batch
#check Review.theorem16
#print axioms Review.theorem16
#check Complexity.appendixA
#print axioms Complexity.appendixA
-- 17 prop:general
#check Bandit.RealInput.proposition17
#print axioms Bandit.RealInput.proposition17
-- 18 thm:vlb
#check Complexity.exceptional
#print axioms Complexity.exceptional
#check J5Hard.stopping
#print axioms J5Hard.stopping
-- 19 lem:vlb-hull
#check J5Hull.hull
#print axioms J5Hull.hull
-- 20 thm:centered
#check Review.Manuscript.Printed.theorem20
#print axioms Review.Manuscript.Printed.theorem20
-- 21 prop:maxlower
#check Review.PaperOnline.proposition21
#print axioms Review.PaperOnline.proposition21
-- 22 app:sample
#check Review.lemma22_sampling
#print axioms Review.lemma22_sampling
-- 23 app:tail
#check Review.lemma23_centers
#print axioms Review.lemma23_centers
#check PaperChecks.lemma23
#print axioms PaperChecks.lemma23
-- 24 lem:slot-replay
#check Review.lemma24_slots
#print axioms Review.lemma24_slots
#check Paper01.SingleLog.PaperSlots.lemma24
#print axioms Paper01.SingleLog.PaperSlots.lemma24

#print Complexity.BiQuery.feasible
#print Complexity.BiQuery.complexity
#print Complexity.BiQuery.LinearRate
#print Review.Manuscript.Observed.Public
#print Review.Manuscript.Observed.KernelOK
#print Review.Manuscript.Observed.Valid
#print Review.Manuscript.Observed.achieves
#print Review.Manuscript.Observed.rounds
#print Review.Manuscript.Observed.target
#print Review.Manuscript.Ratio.MaximumSeparation
#print Matched.Center.sharpRate
#check Review.Manuscript.theorem20
#print axioms Review.Manuscript.theorem20
#check Review.Manuscript.Ratio.maximum_separation
#print axioms Review.Manuscript.Ratio.maximum_separation
#check Matched.Center.paperSplit
#print axioms Matched.Center.paperSplit
#check Matched.Center.by_theorem10
#print axioms Matched.Center.by_theorem10
#check Review.Manuscript.Printed.maximum_separation
#print axioms Review.Manuscript.Printed.maximum_separation
#check Complexity.g2Upper
#print axioms Complexity.g2Upper
#check Complexity.BiQuery.full
#print axioms Complexity.BiQuery.full
#check Complexity.BiQuery.linear_lower
#print axioms Complexity.BiQuery.linear_lower
#check Complexity.BiQuery.linear_upper
#print axioms Complexity.BiQuery.linear_upper
#check Complexity.BiQuery.threshold
#print axioms Complexity.BiQuery.threshold
#check Review.Manuscript.Observed.exact_algorithm
#print axioms Review.Manuscript.Observed.exact_algorithm
#check Review.Manuscript.Observed.exact_lower
#print axioms Review.Manuscript.Observed.exact_lower
#check Review.Manuscript.Observed.sign_conf
#print axioms Review.Manuscript.Observed.sign_conf
#check Review.Manuscript.Observed.pot_step
#print axioms Review.Manuscript.Observed.pot_step
#check Review.Manuscript.Observed.block_run
#print axioms Review.Manuscript.Observed.block_run
#check Review.Manuscript.Observed.sign_upper
#print axioms Review.Manuscript.Observed.sign_upper
#check Review.Manuscript.Observed.expanded
#print axioms Review.Manuscript.Observed.expanded
#check Review.Manuscript.Observed.public_expansion
#print axioms Review.Manuscript.Observed.public_expansion
#check Review.Manuscript.Observed.diracBridge
#print axioms Review.Manuscript.Observed.diracBridge
#check Review.Manuscript.Observed.restrict_sign
#print axioms Review.Manuscript.Observed.restrict_sign
#check Review.Manuscript.Observed.from_sign
#print axioms Review.Manuscript.Observed.from_sign
#check Review.Manuscript.Observed.attainable
#print axioms Review.Manuscript.Observed.attainable
#check Review.Manuscript.Observed.all_lower
#print axioms Review.Manuscript.Observed.all_lower
#check Review.Manuscript.Observed.window_lower
#print axioms Review.Manuscript.Observed.window_lower
#check Review.Manuscript.Observed.polynomial
#print axioms Review.Manuscript.Observed.polynomial
#check Review.Manuscript.Observed.high_confidence
#print axioms Review.Manuscript.Observed.high_confidence

open Lean
private partial def visitProof (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  if let some info := env.checked.get.find? n then
    for c in info.type.getUsedConstants do visitProof env c
    if let some v := info.value? true then
      for c in v.getUsedConstants do visitProof env c
    if let .inductInfo d := info then
      for c in d.ctors do visitProof env c

run_cmd do
  let env ← getEnv
  let (_,s) := (visitProof env `Review.Manuscript.Printed.maximum_separation).run {}
  for n in [`Review.Manuscript.Direct.theorem8, `Matched.core, `Matched.Center.by_theorem10, `Matched.Center.paperSplit,
      `Matched.Center.weighted_hybrid, `Matched.Center.charge_main, `Matched.Center.priors] do
    unless s.contains n do throwError "missing dependency {n}"
    logInfo m!"REACHED {n}"
  for n in [`Matched.Center.sharpExtend, `Matched.Center.sharpEstimator,
      `Matched.Center.uniform, `Complexity.centered_value, `Complexity.sharp_centered_value] do
    if s.contains n then throwError "unexpected dependency {n}"
    logInfo m!"EXCLUDED {n}"
  logInfo m!"PASS printed proof dependency test"

