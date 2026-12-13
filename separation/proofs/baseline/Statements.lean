import RoundTheorems
import TapeTest
import E3Public
import C5Separation
import B6Polynomial
import Batch2Critical
import Batch2Closed
import Batch2Apps
import Batch2Randomized
import G7General
import Edge2BoundaryOptimum
import H8End
import V9Critical
import W4Paper
import W4Complete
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
import M5LP
import Q5Regret
import Q5Law
import V2Theorem
import M5Eleven
import Q5Bounds
import R5Theorem13
import R5Stairs
import M5Staircase
import Q5Sixteen
import B6End
import M5Real
import J5Exceptional
import J5Hull
import J5Center
import J5Uniform
import Q5Dyadic
import M5Dyadic
import Q5Slots
import M5Slots
import M5Table
import M5Honest
import R5Diagonal
import R5Constant
import R5Lambda
import R5Models
import B6Sharp

-- Indexed statements

-- 1  thm:main
#check Review.Manuscript.theoremOne
#print axioms Review.Manuscript.theoremOne

-- A  thm:curve
#check Review.Manuscript.theoremA
#print axioms Review.Manuscript.theoremA
#check PublicRounds.theoremA_balanced
#print axioms PublicRounds.theoremA_balanced

-- B  thm:window
#check Review.Manuscript.theoremB
#print axioms Review.Manuscript.theoremB
#check Review.Manuscript.uniform_limit
#print axioms Review.Manuscript.uniform_limit

-- C  thm:bridge
#check Review.Manuscript.theoremC
#print axioms Review.Manuscript.theoremC
#check RoundBudget.theoremC
#print axioms RoundBudget.theoremC

-- 2  thm:edge
#check RangeProof.precise
#print axioms RangeProof.precise

-- 3  lem:edge-value
#check Edge2.Exact.lemma3
#print axioms Edge2.Exact.lemma3

-- 4  lem:edge-spread
#check Edge2.Exact.lemma4
#print axioms Edge2.Exact.lemma4

-- 5  lem:engine
#check Review.Engine.Paired.Controller.lemma5
#print axioms Review.Engine.Paired.Controller.lemma5
#check Review.Engine.Paired.Controller.finish
#print axioms Review.Engine.Paired.Controller.finish

-- 6  thm:screen
#check Review.Scan.theorem6
#print axioms Review.Scan.theorem6
#check Review.Scan.vanishing
#print axioms Review.Scan.vanishing

-- 7  lem:designated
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

-- 8  thm:critical
#check Complexity.critical
#print axioms Complexity.critical
#check Review.PaperOnline.LP.feasible
#print axioms Review.PaperOnline.LP.feasible
#check Review.PaperOnline.LP.works
#print axioms Review.PaperOnline.LP.works
#check Review.PaperOnline.LP.dimensions
#print axioms Review.PaperOnline.LP.dimensions

-- 9  lem:critical-online
#check Review.PaperOnline.lemma9
#print axioms Review.PaperOnline.lemma9
#check Review.PaperOnline.lemma9_conditional
#print axioms Review.PaperOnline.lemma9_conditional

-- 10  thm:vm
#check Matched.value_lower
#print axioms Matched.value_lower
#check Matched.paper_lower
#print axioms Matched.paper_lower

-- 11  thm:pilot
#check Review.Fine.theorem11
#print axioms Review.Fine.theorem11

-- 12  lem:hybrid
#check Review.rational12
#print axioms Review.rational12

-- 13  thm:rounds
#check Review.Manuscript.theorem13
#print axioms Review.Manuscript.theorem13
#check RoundBudget.theorem13
#print axioms RoundBudget.theorem13

-- 14  thm:stairs
#check RoundBudget.theorem14_complete
#print axioms RoundBudget.theorem14_complete
#check Review.Stair.theorem14
#print axioms Review.Stair.theorem14
#check Review.Stair.theorem14_boundary
#print axioms Review.Stair.theorem14_boundary

-- 15  prop:boundary
#check Edge2.Coarse.Stair.Boundary.critical
#print axioms Edge2.Coarse.Stair.Boundary.critical

-- 16  thm:batch
#check Review.theorem16
#print axioms Review.theorem16
#check Complexity.appendixA
#print axioms Complexity.appendixA

-- 17  prop:general
#check Bandit.RealInput.proposition17
#print axioms Bandit.RealInput.proposition17

-- 18  thm:vlb
#check Complexity.exceptional
#print axioms Complexity.exceptional
#check J5Hard.stopping
#print axioms J5Hard.stopping

-- 19  lem:vlb-hull
#check J5Hull.hull
#print axioms J5Hull.hull

-- 20  thm:centered
#check Complexity.centered_value
#print axioms Complexity.centered_value
#check Matched.Center.value_lower
#print axioms Matched.Center.value_lower

-- 21  prop:maxlower
#check Review.PaperOnline.proposition21
#print axioms Review.PaperOnline.proposition21

-- 22  app:sample
#check Review.lemma22_sampling
#print axioms Review.lemma22_sampling

-- 23  app:tail
#check Review.lemma23_centers
#print axioms Review.lemma23_centers
#check PaperChecks.lemma23
#print axioms PaperChecks.lemma23

-- 24  lem:slot-replay
#check Review.lemma24_slots
#print axioms Review.lemma24_slots
#check Paper01.SingleLog.PaperSlots.lemma24
#print axioms Paper01.SingleLog.PaperSlots.lemma24

-- Extra  extra
#check Review.Manuscript.tableOne
#print axioms Review.Manuscript.tableOne
#check Review.Manuscript.sandwich
#print axioms Review.Manuscript.sandwich
#check Review.Manuscript.models
#print axioms Review.Manuscript.models
#check RoundBudget.diagonal_low
#print axioms RoundBudget.diagonal_low
#check RoundBudget.diagonal_high
#print axioms RoundBudget.diagonal_high
#check RoundBudget.sharp_lower
#print axioms RoundBudget.sharp_lower
#check RoundBudget.theoremC_models
#print axioms RoundBudget.theoremC_models
#check RoundBudget.theorem13_models
#print axioms RoundBudget.theorem13_models
#check Complexity.public_ae
#print axioms Complexity.public_ae
#check Complexity.bimatrix
#print axioms Complexity.bimatrix
#check Complexity.bimatrix_loglog
#print axioms Complexity.bimatrix_loglog

-- Definitions
#print Review.Manuscript.named
#print Review.Manuscript.terminates
#print Review.Manuscript.Q
#print Review.Manuscript.Row
#print Review.Manuscript.TwoSided
#print Review.Manuscript.capped
#print Review.Manuscript.priced
#print Review.Manuscript.single
#print Review.Manuscript.window
#print Review.Manuscript.rounds
#print PublicRounds.Every
#print PublicRounds.Loose
#print PublicRounds.Balanced
#print RoundBudget.threshold
#print RoundBudget.timeBound
#print RoundBudget.exponentCost
#print RoundBudget.depth
#print RoundBudget.Path
#print RoundBudget.attained
#print RoundBudget.productSpec
#print RoundBudget.stairCosts
#print RoundBudget.exactSpec
#print Review.Stair.Upper
#print Review.Solves
#print Review.Fine.W
#print Review.Fine.height
#print Review.Hybrid
#print Edge2.Exact.event
#print Edge2.Exact.distribution
#print Review.Engine.Paired.Controller.Interactive
#print Review.Engine.Paired.Controller.Certified
#print Review.Scan.error
#print Review.Scan.dense
#print Review.Scan.screened
#print Review.Scan.OpenRule.passed
#print Review.Scan.OpenRule.fail
#print Review.Scan.OpenRule.chooser
#print Review.Scan.OpenRule.failure
#print Review.Scan.fraction
#print Review.Scan.quota
#print Review.Scan.rounds
#print Review.Scan.per
#print Review.PaperOnline.benchmark
#print Review.PaperOnline.reward
#print Review.PaperOnline.LP.Feasible
#print Review.PaperOnline.Conditional
#print Review.PaperOnline.conditionalRisk
#print Bandit.RealInput.Estimates

-- Common and earlier declarations
#print Thin.paperF
#print Thin.Q
#check Thin.theoremOne
#print axioms Thin.theoremOne
#check Thin.all_dimensions
#print axioms Thin.all_dimensions
#check Thin.column_linear
#check Thin.finite_upper
#check Thin.fixed_batches
#check Thin.fixed_ratio
#check Thin.uniform_ratio
#check Thin.full_range
#check Thin.full_upper
#check Thin.machine
#check Thin.blocks
#check Thin.make_frames
#check Thin.Frame.causal
#check Thin.Frame.observed
#check Thin.Frame.paid
#check Thin.accept_ok
#check Thin.lottery
#check Thin.from_frames
#check Thin.Block.solve
#check Thin.seed_good
#check Thin.Reach.spend
#check Thin.Reach.terminal
#check Thin.decode_ok
#print Thin.Param
#print Thin.BlockParam
#print Thin.raw
#print Thin.credit
#print Thin.step
#print Edge2.Secure
#check Edge2.Advice.optimalRow
#check Edge2.Advice.exactRow
#print RangeProof.D
#print RangeProof.F
#print Bandit.Limited
#print Complexity.Exact
#print Complexity.Stable
#print Complexity.Admissible
#print Complexity.Between
#print Complexity.unrestricted
#print Complexity.optimum
#check Complexity.standard
#check Complexity.value_rate
#check Complexity.strategy_rate
#check Complexity.divergence
#check Complexity.polynomial
#check Complexity.sharp
#check Complexity.quadratic
#check Complexity.estimate
#check Complexity.separated
#check Edge2.Coarse.Stair.ratio

#print Matched.Halting
#check Matched.value_lower
#check Matched.paper_lower
#check Matched.fine
#check Matched.matched_priors
#check Matched.indistinguishable
#check Matched.converse
#check Bandit.value_upper
#check Bandit.accuracy
#check Bandit.realizes
#check Matched.Rare.hidden
#check Complexity.hidden_zeros
#check Complexity.micro
#check Complexity.nearOpt

#print RangeProof.HaltingColumn
#print Edge2.Rewards
#check RangeProof.strategy_lower
#check RangeProof.strategy_paper
#print Edge2.Advice.Promised
#print Edge2.Advice.Solver
#print Edge2.Advice.Almost
#print Edge2.Advice.standard
#check Edge2.Advice.size
#check Edge2.Advice.exactRow
#check Edge2.Advice.optimalRow
#check RangeProof.public_lower
#check RangeProof.given_value
#check Complexity.public_ae
#check Edge2.Coarse.Stair.staircase
#check Edge2.Coarse.Stair.Boundary.critical
#print Complexity.General
#print Complexity.Nash
#check Complexity.reduction
#check Complexity.bimatrix
#check Complexity.bimatrix_loglog

#print Complexity.Dcost
#check Complexity.critical
#check Complexity.appendixA
#print Batch2.Parameters
#check Batch2.exists_simulator
#check Batch2.unconditional_query_bound
#check Batch2.Online.compare_all
#check Batch2.Online.min_payoff
#check Batch2.Lower.randomized
#check Batch2.Apps.margins
#check Batch2.Apps.optimization

#print Unified.Solves
#print Unified.Feasible
#print Unified.PathSolves
#print Unified.PathFeasible
#print Unified.PathLog
#print Unified.depth
#print Unified.cap
#print Unified.opt
#print BinaryReduction.WholeWindow.Good
#print Paper01.FrontBudget.ExponentBudget
#check Unified.curve
#check Unified.hardA
#check Unified.theoremA
#check Unified.hardB
#check Unified.theoremB
#check Unified.theoremB_limit
#check Unified.scaled
#check Unified.depth_cost
#check Unified.DecisionAudit.decision_event
#check Unified.DecisionAudit.output_event
#print Posterior.Records.Policy
#print Posterior.Records.Experiment
#print Posterior.Records.markMixture
#print Posterior.Records.prob
#print Posterior.Records.Link
#check Posterior.Records.sumProb
#check Posterior.endpoint
#check Unified.ComplexBound.real_tail
#check Posterior.Records.policy_l1
#check Posterior.Records.test
#check Posterior.Records.finite_scale
#check Posterior.Records.tail
