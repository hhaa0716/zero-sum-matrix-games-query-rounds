import AdaptiveSuccess
import AdaptiveTranscript
import BatchListPlan
import BudgetMatch
import CachedCompiler
import CachedRandomizedCompiler
import CausalCompiler
import CausalComposition
import CenterObjectives
import CoinAveraging
import CollisionBound
import ColumnSampling
import CommonSubgradient
import CostPadding
import DegreeOne
import DegreeOneAlgorithm
import DegreeOneCompiled
import DegreeOneCounting
import DegreeOneHard
import DegreeOneOptimal
import DegreeOneProtocol
import DegreeOneSaddle
import DegreeOneSelection
import DegreeTwoExecutor
import DegreeZero
import DenseBasicAsymptotic
import DenseBasicCost
import DenseBasicSchedule
import DenseBasicTrace
import DenseCenterParameters
import DenseCenters
import DenseConfidence
import DenseCounts
import DenseDrawRound
import DenseExplicit
import DenseLocalLaw
import DenseLowerAdapters
import DenseLowerMatch
import DenseMain
import DenseMainSeed
import DenseMatching
import DenseOuter
import DensePairCausal
import DensePairStep
import DensePathCost
import DensePotential
import DensePrefix
import DensePrivateCausal
import DenseQueryUpper
import DenseRun
import DenseSampling
import DenseSchedule
import DenseSeedCausal
import DenseSeedSlot
import DenseSeedStage
import DenseStage
import DenseStageAnswer
import DenseStageCausality
import DenseStageLaw
import DenseStateKernel
import DenseTapeTrace
import DenseTransfer
import DenseTrialOutcome
import DenseTrialPaths
import DenseUniformLaw
import DenseUniformPath
import DeterministicGuarantees
import DrawApplications
import DrawCounts
import DyadicCount
import DyadicParameters
import EarlyPublic
import EarlyPublicCausal
import EarlyPublicDecision
import EarlyPublicMeasured
import EarlyPublicPlan
import EarlyPublicProbability
import EarlyPublicRaw
import EarlyPublicRun
import EarlyPublicStage
import EmpiricalStep
import EstimatorBound
import EstimatorLower
import FiniteImageLaw
import FixedDenseBudget
import GameAlternative
import GroupMarks
import GroupedCausality
import GroupedCoupleStep
import GroupedCutoff
import GroupedDraws
import GroupedEarlyExit
import GroupedEarlyLaw
import GroupedEarlyResources
import GroupedFinalRates
import GroupedKernel
import GroupedMain
import GroupedOuter
import GroupedParameters
import GroupedPathBudget
import GroupedPathQueries
import GroupedPrefix
import GroupedPrivateAtom
import GroupedPrivateMain
import GroupedPrivateTrial
import GroupedQueryUpper
import GroupedReadState
import GroupedRoundQueries
import GroupedRowDraw
import GroupedSafeTrial
import GroupedSeedStage
import GroupedSingleton
import GroupedStageAnswer
import GroupedStageCompiler
import GroupedStageLaw
import GroupedSurveyCode
import GroupedTransition
import GroupedTrial
import GroupedUniformRates
import HardClass
import HiddenPathValues
import HingeOptimality
import HingeRational
import InitialRows
import IntervalQueryProtocol
import IntervalSolver
import InverseMix
import LasVegasActual
import LasVegasEntries
import LasVegasRates
import ManuscriptBudgets
import ManuscriptIdentities
import ManuscriptMixing
import ManuscriptSampleSizes
import MarkCounts
import NearAnswers
import NearAsymptotics
import NearBoardGame
import NearBoards
import NearCeil
import NearExpected
import NearExpectedModel
import NearExpectedRates
import NearMain
import NearModel
import NearOracle
import NearPolylog
import NearPrefix
import NearRates
import NearRisk
import NearRiskCore
import NearRiskTrace
import NearSampling
import NearSamplingAggregate
import NearSamplingColumns
import NearSamplingNested
import NearSamplingRows
import NearSimulation
import NearStrong
import NearUnion
import NearWeak
import NearWeakIdentities
import OriginalQueryUpper
import OriginalStageCost
import OriginalStageProtocol
import OutputMatch
import PathCollision
import PathTranscript
import PathValueBridge
import PrecisionBudget
import ProductBad
import PromisedFamily
import RandomTransfer
import RandomizedCompiler
import RationalCenterDomain
import RationalCenters
import RationalDenseCharge
import RationalFaceTest
import RationalGame
import RationalLP
import RationalRestricted
import RationalTestGame
import RationalTrialThresholds
import RealPromise
import Relabel
import RestrictedSolve
import RoundBound
import RowSampling
import RowSelector
import SamplingHit
import SamplingNet
import SamplingSeparation
import SamplingWeights
import SearchAggregation
import SearchBound
import SearchLower
import SearchOracle
import SearchQueryModel
import SearchWitness
import SectionEight
import SeededStages
import SparseAlgorithm
import SparseBaseline
import SparseCost
import SparseCostScale
import SparseDual
import SparseExample
import SparseFeasible
import SparseInput
import SparseInputUpper
import SparseLocality
import SparseMass
import SparseMatching
import SparseMix
import SparseOuter
import SparsePayoff
import SparsePrivateWitness
import SparseProtocol
import SparseProtocolCost
import SparseRates
import SparseRun
import SparseSchedule
import SparseScheduleCost
import SparseTerminal
import SparseUpper
import StageBudget
import TerminalCompletion
import ThresholdCounts
import TrialPaths
import TrialTree
import Truncation
import UniformBlocks
import UniformCompletion
import UniformTree
import UniformTreePath
import UniformTriple
import UpperAudit
import ValueQueryModel
import VaryingReplay
import VaryingSeed
import VaryingTree
import VirtualRow
import ZeroError
import ZeroErrorSampling
import ZeroPublicCausal
import ZeroPublicFinal
import ZeroPublicMeas
import ZeroPublicProduct
import ZeroPublicRisk
import ZeroPublicSampler
import ZeroPublicScale
import ZeroPublicSchedule
import ZeroPublicSingleton
import ZeroPublicSolver

#print axioms Paper01.Upper.AdaptiveSuccess.capped_agrees
#print axioms Paper01.Upper.AdaptiveSuccess.capped_cost
#print axioms Paper01.Upper.AdaptiveSuccess.capped_output_guarantee
#print axioms Paper01.Upper.AdaptiveSuccess.failure_from_histories
#print axioms Paper01.Upper.AdaptiveSuccess.five_sixths
#print axioms Paper01.Upper.AdaptiveSuccess.fresh_call
#print axioms Paper01.Upper.AdaptiveSuccess.joint_success
#print axioms Paper01.Upper.AdaptiveSuccess.measurable_badAt
#print axioms Paper01.Adaptive.Experiment.estimate_eq_of_not_bad
#print axioms Paper01.Adaptive.Experiment.success_count_le
#print axioms Paper01.Adaptive.bit_runs_eq_unless_hit
#print axioms Paper01.Adaptive.capped_budget
#print axioms Paper01.Adaptive.capped_run_eq_when_affordable
#print axioms Paper01.Adaptive.follows_run
#print axioms Paper01.Adaptive.not_correct_for_both
#print axioms Paper01.Adaptive.queryCount_succ
#print axioms Paper01.Adaptive.run_eq_on_simulated_queries
#print axioms Paper01.Adaptive.run_length
#print axioms Paper01.Adaptive.sum_fin_batch_lengths
#print axioms Paper01.Adaptive.sum_range_batch_lengths
#print axioms Paper01.Upper.BatchListPlan.covers
#print axioms Paper01.Upper.BatchListPlan.packet_take
#print axioms Paper01.Upper.BatchListPlan.padding_cost
#print axioms Paper01.Upper.BudgetMatch.dense_budget_search_lower
#print axioms Paper01.Upper.BudgetMatch.fixed_precision_subquadratic
#print axioms Paper01.Upper.BudgetMatch.linear_budget_subquadratic
#print axioms Paper01.Upper.CachedCompiler.agree_iff
#print axioms Paper01.Upper.CachedCompiler.cached_agree
#print axioms Paper01.Upper.CachedCompiler.cached_batch_le
#print axioms Paper01.Upper.CachedCompiler.cached_causal
#print axioms Paper01.Upper.CachedCompiler.cached_count
#print axioms Paper01.Upper.CachedCompiler.cached_seen
#print axioms Paper01.Upper.CachedCompiler.compile
#print axioms Paper01.Upper.CachedCompiler.mem_seen
#print axioms Paper01.Upper.CachedRandomizedCompiler.compile
#print axioms Paper01.Upper.CausalCompiler.agreement_of_same_record
#print axioms Paper01.Upper.CausalCompiler.compiled_cost
#print axioms Paper01.Upper.CausalCompiler.compiled_output
#print axioms Paper01.Upper.CausalCompiler.compiled_rounds
#print axioms Paper01.Upper.CausalCompiler.append_causal
#print axioms Paper01.Upper.CausalCompiler.append_cost
#print axioms Paper01.Upper.CausalCompiler.stages_causal
#print axioms Paper01.Upper.CausalCompiler.stages_cost
#print axioms Paper01.RationalCenters.dense_objective
#print axioms Paper01.RationalCenters.sparse_objective
#print axioms HiddenPath.CoinAveraging.uniform_inputs_upper_bound
#print axioms Lean01.CollisionBound.adaptive_count
#print axioms Lean01.CollisionBound.batch_count
#print axioms Lean01.CollisionBound.batch_probability
#print axioms Lean01.CollisionBound.cellwise_batch_count
#print axioms Lean01.CollisionBound.hitAt_count
#print axioms Paper01.ColumnSampling.coalesce
#print axioms Paper01.ColumnSampling.column_sampling_explicit
#print axioms Paper01.ColumnSampling.column_sampling_lemma
#print axioms Paper01.ColumnSampling.covers_iff_transfer
#print axioms Paper01.ColumnSampling.threshold_failure
#print axioms Paper01.ColumnSampling.transfer_cover_failure
#print axioms Paper01.Upper.CommonSubgradient.common_slope
#print axioms Paper01.Upper.CommonSubgradient.direction_coeff
#print axioms Paper01.Upper.CommonSubgradient.loss_eq
#print axioms Paper01.Upper.CommonSubgradient.one_direction
#print axioms Paper01.Upper.CommonSubgradient.scalar_support
#print axioms Paper01.Upper.CommonSubgradient.selected_center_subgradient
#print axioms Paper01.Upper.CommonSubgradient.sum_support
#print axioms Paper01.Upper.CostPadding.exact_cost
#print axioms Paper01.Upper.CostPadding.padded_output
#print axioms Paper01.Upper.CostPadding.prefix_eq
#print axioms Paper01.Upper.CostPadding.searchGuarantee
#print axioms Paper01.Upper.CostPadding.tape_cost
#print axioms Paper01.Upper.CostPadding.valueGuarantee
#print axioms Paper01.Upper.DegreeOne.Weights.virtual_le_one
#print axioms Paper01.Upper.DegreeOne.determined
#print axioms Paper01.Upper.DegreeOne.extend_col
#print axioms Paper01.Upper.DegreeOne.extend_row
#print axioms Paper01.Upper.DegreeOne.lift_core
#print axioms Paper01.Upper.DegreeOne.retained_closed
#print axioms Paper01.Upper.DegreeOne.retention_from_observations
#print axioms Paper01.Upper.DegreeOne.same_row_of_edges
#print axioms Paper01.Upper.DegreeOne.Guarantee.spec
#print axioms Paper01.Upper.DegreeOne.second_round
#print axioms Paper01.Upper.DegreeOne.compiled_degree_one
#print axioms Paper01.Upper.DegreeOne.value_error_scale
#print axioms Paper01.Upper.DegreeOneCounting.average
#print axioms Paper01.Upper.DegreeOneCounting.cost_eq
#print axioms Paper01.Upper.DegreeOneCounting.distinct_hits
#print axioms Paper01.Upper.DegreeOneCounting.ind_le_one
#print axioms Paper01.Upper.DegreeOneCounting.ind_nonneg
#print axioms Paper01.Upper.DegreeOneCounting.miss_eq
#print axioms Paper01.Upper.DegreeOneCounting.search_count
#print axioms Paper01.Upper.DegreeOneCounting.value_count
#print axioms Paper01.Upper.DegreeOneHard.base_independent
#print axioms Paper01.Upper.DegreeOneHard.certificate
#print axioms Paper01.Upper.DegreeOneHard.heavy
#print axioms Paper01.Upper.DegreeOneHard.off
#print axioms Paper01.Upper.DegreeOneHard.value
#print axioms Paper01.Upper.DegreeOneOptimal.exactly_two
#print axioms Paper01.Upper.DegreeOneOptimal.search_bound
#print axioms Paper01.Upper.DegreeOneOptimal.single_batch_quadratic
#print axioms Paper01.Upper.DegreeOneOptimal.value_bound
#print axioms Paper01.Upper.DegreeOne.two_batches
#print axioms Paper01.Upper.DegreeOne.exists_coreCertificate
#print axioms Paper01.Upper.DegreeOne.batch_cost
#print axioms Paper01.Upper.DegreeOne.bottom_selection
#print axioms Paper01.Upper.DegreeOne.observed_core
#print axioms Paper01.Upper.DegreeOne.observed_ext
#print axioms Paper01.Upper.DegreeOne.observed_sparse
#print axioms Paper01.Upper.DegreeOne.secondBatch_cost
#print axioms Paper01.Upper.DegreeOne.top_selection
#print axioms Paper01.Upper.DegreeTwoExecutor.compile
#print axioms Paper01.Upper.DegreeTwoExecutor.decode_observed
#print axioms Paper01.Upper.DegreeZero.one_batch
#print axioms Paper01.Upper.DenseCounts.basic_sample_counts
#print axioms Paper01.Upper.DenseBasicCost.preRows_entropy
#print axioms Paper01.Upper.DenseBasicCost.preRows_le
#print axioms Paper01.Upper.DenseBasicCost.preRows_pos
#print axioms Paper01.Upper.DenseBasicSchedule.batches_le
#print axioms Paper01.Upper.DenseBasicSchedule.delta_pos
#print axioms Paper01.Upper.DenseBasicSchedule.entrySlots_order
#print axioms Paper01.Upper.DenseBasicSchedule.lineSlots_order
#print axioms Paper01.Upper.DenseBasicSchedule.queries_order
#print axioms Paper01.Upper.DenseBasicTrace.cover_cost
#print axioms Paper01.Upper.DenseBasicTrace.empirical_cost
#print axioms Paper01.Upper.DenseBasicTrace.execute_spec
#print axioms Paper01.Upper.DenseBasicTrace.instrument_cost
#print axioms Paper01.Upper.DenseBasicTrace.instrument_result
#print axioms Paper01.DensePotential.clipping_total_for_precision
#print axioms Paper01.DensePotential.actual_centers_charge
#print axioms Paper01.DensePotential.center_exists
#print axioms Paper01.DensePotential.feasible_segment
#print axioms Paper01.DensePotential.nested_center_charges
#print axioms Paper01.DensePotential.paper_centers_charges
#print axioms Paper01.DensePotential.selectCenter_known_rows
#print axioms Paper01.DensePotential.selectCenter_spec
#print axioms Paper01.Upper.DenseConfidence.confidence_logs
#print axioms Paper01.Upper.DenseConfidence.eventCoefficient_nonneg
#print axioms Paper01.Upper.DenseConfidence.eventCount_le
#print axioms Paper01.Upper.DenseConfidence.event_budget
#print axioms Paper01.Upper.DenseConfidence.joint_success
#print axioms Paper01.Upper.DenseConfidence.normalizedLogs_bounds
#print axioms Paper01.Upper.DenseConfidence.xi_pos
#print axioms Paper01.Upper.DenseCounts.step_counts
#print axioms Paper01.DenseDrawRound.counted_cover
#print axioms Paper01.DenseDrawRound.counted_flat_failure
#print axioms Paper01.DenseDrawRound.counted_triple_failure
#print axioms Paper01.DenseDrawRound.empiricalDraws_pos
#print axioms Paper01.Upper.DenseExplicit.allowance_range
#print axioms Paper01.Upper.DenseExplicit.costs
#print axioms Paper01.Upper.DenseExplicit.stage_parameters
#print axioms Paper01.Upper.DenseExplicit.total_failure
#print axioms Paper01.DenseLocalLaw.flat_failure
#print axioms Paper01.DenseLocalLaw.flat_failure_of_cover
#print axioms Paper01.DenseLocalLaw.secondary_total
#print axioms Paper01.DenseLocalLaw.triple_failure
#print axioms Paper01.DenseLocalLaw.triple_failure_of_cover
#print axioms Paper01.DenseLocalLaw.weight_nonneg
#print axioms Paper01.DenseLocalLaw.weight_total
#print axioms Paper01.Upper.DenseLowerAdapters.direct_comparison
#print axioms Paper01.Upper.DenseLowerAdapters.families
#print axioms Paper01.Upper.DenseLowerAdapters.outcome_event
#print axioms Paper01.Upper.DenseLowerAdapters.performance
#print axioms Paper01.Upper.DenseLowerAdapters.sectionEight
#print axioms Paper01.Upper.DenseLowerMatch.all_necessary
#print axioms Paper01.Upper.DenseLowerMatch.basic_budget_subquadratic
#print axioms Paper01.Upper.DenseMain.basic_dense_bounds
#print axioms Paper01.Upper.DenseMain.failure_le
#print axioms Paper01.Upper.DenseMain.inner_steps
#print axioms Paper01.Upper.DenseMain.protocol_cost
#print axioms Paper01.Upper.DenseMainSeed.success_probability
#print axioms Paper01.Upper.DenseMatching.square_root_matching
#print axioms Paper01.Upper.DenseOuter.failure_bound
#print axioms Paper01.Upper.DenseOuter.update_valid
#print axioms Paper01.Upper.DensePairCausal.cons_coupled
#print axioms Paper01.Upper.DensePairCausal.coupled_refl
#print axioms Paper01.Upper.DensePairCausal.instrument_coupled
#print axioms Paper01.Upper.DensePairStep.colAnswer_eq
#print axioms Paper01.Upper.DensePairStep.cover_eq
#print axioms Paper01.Upper.DensePairStep.empirical_eq
#print axioms Paper01.Upper.DensePairStep.local_eq
#print axioms Paper01.Upper.DensePathCost.all_path_cost
#print axioms Paper01.Upper.DensePathCost.path_spec
#print axioms Paper01.DensePotential.clipping_charge
#print axioms Paper01.DensePotential.clipping_total
#print axioms Paper01.DensePotential.potential_le
#print axioms Paper01.DensePotential.potential_nonneg
#print axioms Paper01.DensePotential.residual_above
#print axioms Paper01.DensePotential.residual_dimension
#print axioms Paper01.DensePotential.residual_nonneg
#print axioms Paper01.Upper.DensePrefix.advance_write_ne
#print axioms Paper01.Upper.DensePrefix.branchRows_write_before
#print axioms Paper01.Upper.DensePrefix.localData_write_ne
#print axioms Paper01.Upper.DensePrefix.sampleGood_write_ne
#print axioms Paper01.Upper.DensePrefix.validPrefix_write
#print axioms Paper01.Upper.DensePrefix.validPrefix_zero
#print axioms Paper01.Upper.DensePrefix.write_covered_self
#print axioms Paper01.Upper.DensePrefix.write_dualRows_self
#print axioms Paper01.Upper.DensePrefix.write_estimatedCols_self
#print axioms Paper01.Upper.DensePrivateCausal.stage_next
#print axioms Paper01.Upper.DensePrivateCausal.stage_same
#print axioms Paper01.Upper.DenseQueryUpper.public_solver
#print axioms Paper01.Upper.DenseQueryUpper.realized
#print axioms Paper01.Upper.DenseRun.at_most_one_mark
#print axioms Paper01.Upper.DenseRun.feasible_segment
#print axioms Paper01.Upper.DenseRun.good_trace_column
#print axioms Paper01.Upper.DenseRun.known_mono
#print axioms Paper01.Upper.DenseRun.local_charge
#print axioms Paper01.Upper.DenseRun.marked_count
#print axioms Paper01.Upper.DenseRun.payoff_eq
#print axioms Paper01.Upper.DenseRun.step_seg_min
#print axioms Paper01.DenseSampling.column_hitting_transfer
#print axioms Paper01.DenseSampling.row_hitting_transfer
#print axioms Paper01.Upper.DenseSchedule.capped_grouped_query_budget
#print axioms Paper01.Upper.DenseSchedule.grouped_query_budget
#print axioms Paper01.Upper.DenseSchedule.stageCost
#print axioms Paper01.Upper.DenseSeedCausal.causal
#print axioms Paper01.Upper.DenseSeedCausal.raw_bound
#print axioms Paper01.Upper.DenseSeedCausal.rounds_eq
#print axioms Paper01.Upper.DenseSeedSlot.slot_at
#print axioms Paper01.Upper.DenseSeedStage.causal
#print axioms Paper01.Upper.DenseSeedStage.cost
#print axioms Paper01.Upper.DenseStage.feasible_output
#print axioms Paper01.Upper.DenseStage.localData_agrees
#print axioms Paper01.Upper.DenseStage.local_center
#print axioms Paper01.Upper.DenseStage.local_opt
#print axioms Paper01.Upper.DenseStage.produce_trace
#print axioms Paper01.Upper.DenseStage.rows_mono
#print axioms Paper01.Upper.DenseStage.rows_spec
#print axioms Paper01.Upper.DenseStageAnswer.answer_sound
#print axioms Paper01.Upper.DenseStageAnswer.cap_at_step
#print axioms Paper01.Upper.DenseStageAnswer.early_sound
#print axioms Paper01.Upper.DenseStageCausality.center_opt_before_draws
#print axioms Paper01.Upper.DenseStageCausality.colAnswer_eq
#print axioms Paper01.Upper.DenseStageCausality.continued_agreement
#print axioms Paper01.Upper.DenseStageCausality.execute_same
#print axioms Paper01.Upper.DenseStageCausality.instrument_same
#print axioms Paper01.Upper.DenseStageCausality.known_feasible_eq
#print axioms Paper01.Upper.DenseStageCausality.local_read_eq
#print axioms Paper01.Upper.DenseStageLaw.chance_unit
#print axioms Paper01.Upper.DenseStageLaw.kernel_nonneg
#print axioms Paper01.Upper.DenseStageLaw.kernel_total
#print axioms Paper01.Upper.DenseStageLaw.prefix_failure
#print axioms Paper01.Upper.DenseStageLaw.trial_event
#print axioms Paper01.Upper.DenseStageLaw.trial_event_draws
#print axioms Paper01.Upper.DenseStageLaw.trial_transfer
#print axioms Paper01.Upper.DenseStateKernel.asMix_eq
#print axioms Paper01.Upper.DenseStateKernel.failure_le
#print axioms Paper01.Upper.DenseStateKernel.failure_le_draws
#print axioms Paper01.Upper.DenseStateKernel.failure_of_cover
#print axioms Paper01.Upper.DenseStateKernel.firstLaw_agrees
#print axioms Paper01.Upper.DenseStateKernel.good_iff
#print axioms Paper01.Upper.DenseStateKernel.prior_eq
#print axioms Paper01.Upper.DenseStateKernel.solver_agrees
#print axioms Paper01.Upper.DenseStateKernel.solver_valid
#print axioms Paper01.Upper.DenseStateKernel.weight_nonneg
#print axioms Paper01.Upper.DenseStateKernel.weight_total
#print axioms Paper01.Upper.DenseTapeTrace.cost_one_tape
#print axioms Paper01.Upper.DenseTapeTrace.outcome_eq_terminal
#print axioms Paper01.Upper.DenseTapeTrace.report_next
#print axioms Paper01.Upper.DenseTransfer.dot_add_const
#print axioms Paper01.Upper.DenseTransfer.dot_add_weights
#print axioms Paper01.Upper.DenseTransfer.dot_mono
#print axioms Paper01.Upper.DenseTransfer.dot_swap
#print axioms Paper01.Upper.DenseTransfer.transfer
#print axioms Paper01.Upper.DenseTransfer.true_primal_le
#print axioms Paper01.Upper.DenseTrialOutcome.conditional_bound
#print axioms Paper01.Upper.DenseTrialOutcome.decision_failure
#print axioms Paper01.Upper.DenseTrialOutcome.surveyWeight_nonneg
#print axioms Paper01.Upper.DenseTrialOutcome.surveyWeight_total
#print axioms Paper01.Upper.DenseTrialPaths.bad_mass_eq
#print axioms Paper01.Upper.DenseTrialPaths.mass_nonneg
#print axioms Paper01.Upper.DenseTrialPaths.mass_total
#print axioms Paper01.Upper.DenseUniformLaw.draw_atom
#print axioms Paper01.Upper.DenseUniformLaw.draw_observed
#print axioms Paper01.Upper.DenseUniformLaw.measurable_draw
#print axioms Paper01.Upper.DenseUniformLaw.private_tape_chance
#print axioms Paper01.Upper.DenseUniformLaw.private_tape_prefix_bound
#print axioms Paper01.Upper.DenseUniformLaw.uniform_outer_seed_chance
#print axioms Paper01.Upper.DenseUniformPath.drawPath_atom
#print axioms Paper01.Upper.DenseUniformPath.stage_atom
#print axioms Paper01.Upper.DenseUniformPath.stage_failure
#print axioms Paper01.Upper.DeterministicGuarantees.padded_record
#print axioms Paper01.Upper.DeterministicGuarantees.to_guarantees
#print axioms Paper01.DrawApplications.columns
#print axioms Paper01.DrawApplications.empirical_payoffs
#print axioms Paper01.DrawApplications.row_cohort
#print axioms Paper01.DrawCounts.column_budget
#print axioms Paper01.DrawCounts.column_family_budget
#print axioms Paper01.DrawCounts.empirical_budget
#print axioms Paper01.DrawCounts.netSize_pos
#print axioms Paper01.DrawCounts.net_budgets
#print axioms Paper01.DrawCounts.positive_draws
#print axioms Paper01.DrawCounts.row_budget
#print axioms Paper01.DensePotential.dyadic_threshold_count
#print axioms Paper01.Upper.clippingExponent_min
#print axioms Paper01.Upper.clipping_factor_growth
#print axioms Paper01.Upper.potentialDepth_covers
#print axioms Paper01.Upper.potential_charge_constant
#print axioms Paper01.Upper.EarlyPublic.decodes_stopped
#print axioms Paper01.Upper.EarlyPublic.history_run
#print axioms Paper01.Upper.EarlyPublic.plan_causal
#print axioms Paper01.Upper.EarlyPublic.plan_cost
#print axioms Paper01.Upper.EarlyPublic.query_upper
#print axioms Paper01.Upper.EarlyPublic.realized
#print axioms Paper01.Upper.EarlyPublicCausal.exec_coupled
#print axioms Paper01.Upper.EarlyPublicDecision.exec_eq
#print axioms Paper01.Upper.EarlyPublicDecision.exec_succ
#print axioms Paper01.Upper.EarlyPublicDecision.exec_zero
#print axioms Paper01.Upper.EarlyPublicDecision.past_decision
#print axioms Paper01.Upper.EarlyPublicDecision.pathExec_succ
#print axioms Paper01.Upper.EarlyPublic.cost_measurable
#print axioms Paper01.Upper.EarlyPublic.plan_event
#print axioms Paper01.Upper.EarlyPublicStage.cost
#print axioms Paper01.Upper.EarlyPublicStage.stage_plan_measurable
#print axioms Paper01.Upper.EarlyPublicProbability.event_law
#print axioms Paper01.Upper.EarlyPublicProbability.failure_bound
#print axioms Paper01.Upper.EarlyPublicProbability.finite_range
#print axioms Paper01.Upper.EarlyPublicProbability.stage_failure
#print axioms Paper01.Upper.EarlyPublicProbability.success_probability
#print axioms Paper01.Upper.EarlyPublicRaw.path_answer
#print axioms Paper01.Upper.EarlyPublicRun.cost
#print axioms Paper01.Upper.EarlyPublicRun.exec_eq_raw
#print axioms Paper01.Upper.EarlyPublicRun.slot_bound
#print axioms Paper01.Upper.EarlyPublicStage.causal
#print axioms Paper01.Upper.EarlyPublicStage.exec_coupled
#print axioms Paper01.EmpiricalStep.dual_and_estimates
#print axioms Paper01.Estimation.capped_estimator_bound
#print axioms Paper01.Estimation.capped_input_count
#print axioms Paper01.Estimation.countCorrect_add_le
#print axioms Paper01.Estimation.success_fraction
#print axioms Paper01.Estimation.estimator_expected_queries
#print axioms Paper01.Upper.FiniteImageLaw.event
#print axioms Paper01.Upper.FiniteImageLaw.nonneg
#print axioms Paper01.Upper.FiniteImageLaw.total
#print axioms Paper01.Upper.FiniteImageLaw.transport
#print axioms Paper01.FixedDenseBudget.fixed_precision_allowance
#print axioms Paper01.FixedDenseBudget.quarter_to_three_halves
#print axioms Paper01.GameAlternative.dot_apply
#print axioms Paper01.GameAlternative.pay_swap
#print axioms Paper01.GameAlternative.restricted_saddle
#print axioms Paper01.GameAlternative.row_of_infeasible
#print axioms Paper01.Upper.GroupMarks.binomial_tail
#print axioms Paper01.Upper.GroupMarks.good_of_estimates
#print axioms Paper01.Upper.GroupMarks.no_row_reaches
#print axioms Paper01.Upper.GroupMarks.recurrence
#print axioms Paper01.Upper.GroupMarks.section_five_no_abort
#print axioms Paper01.Upper.GroupMarks.tail_update
#print axioms Paper01.Upper.GroupedCausality.exec_answer
#print axioms Paper01.Upper.GroupedCausality.exec_cost
#print axioms Paper01.Upper.GroupedCausality.exec_count
#print axioms Paper01.Upper.GroupedCausality.exec_coupled
#print axioms Paper01.Upper.GroupedCausality.exec_eq_instrument
#print axioms Paper01.Upper.GroupedCausality.exec_succ
#print axioms Paper01.Upper.GroupedCausality.pathExec_answer
#print axioms Paper01.Upper.GroupedCausality.stage_next
#print axioms Paper01.Upper.GroupedCausality.stage_same
#print axioms Paper01.Upper.GroupedCoupleStep.parts
#print axioms Paper01.Upper.GroupedCutoff.empty_group
#print axioms Paper01.Upper.GroupedCutoff.extend_coverage
#print axioms Paper01.Upper.GroupedCutoff.finite_prefix
#print axioms Paper01.Upper.GroupedCutoff.finite_prefix_from_estimates
#print axioms Paper01.Upper.GroupedCutoff.finite_prefix_from_estimates_until
#print axioms Paper01.Upper.GroupedCutoff.finite_prefix_until
#print axioms Paper01.Upper.GroupedDraws.law_nonneg
#print axioms Paper01.Upper.GroupedDraws.law_total
#print axioms Paper01.Upper.GroupedDraws.observed_card
#print axioms Paper01.Upper.GroupedDraws.survey_failure
#print axioms Paper01.Upper.GroupedEarlyExit.before_loss
#print axioms Paper01.Upper.GroupedEarlyExit.loop_sound
#print axioms Paper01.Upper.GroupedEarlyExit.stopped_bad_mass
#print axioms Paper01.Upper.GroupedEarlyExit.issued_le
#print axioms Paper01.Upper.GroupedEarlyExit.past_decision
#print axioms Paper01.Upper.GroupedEarlyExit.pathTrace_cost
#print axioms Paper01.Upper.GroupedFinalRates.grouped_query_upper
#print axioms Paper01.Upper.GroupedFinalRates.wins_iff
#print axioms Paper01.Upper.GroupedKernel.failure
#print axioms Paper01.Upper.GroupedKernel.mass_nonneg
#print axioms Paper01.Upper.GroupedKernel.mass_total
#print axioms Paper01.Upper.GroupedMain.failure_le
#print axioms Paper01.Upper.GroupedMain.law_nonneg
#print axioms Paper01.Upper.GroupedMain.law_total
#print axioms Paper01.Upper.GroupedMain.stage_failure
#print axioms Paper01.Upper.GroupedOuter.failure_bound
#print axioms Paper01.Upper.GroupedParameters.allowance_range
#print axioms Paper01.Upper.GroupedParameters.columns_entropy
#print axioms Paper01.Upper.GroupedParameters.delta_pos
#print axioms Paper01.Upper.GroupedParameters.empirical_count
#print axioms Paper01.Upper.GroupedParameters.empirical_entropy
#print axioms Paper01.Upper.GroupedParameters.eta_pos
#print axioms Paper01.Upper.GroupedParameters.failure_sum
#print axioms Paper01.Upper.GroupedParameters.kappa_pos
#print axioms Paper01.Upper.GroupedParameters.stage_entries
#print axioms Paper01.Upper.GroupedParameters.steps_pos
#print axioms Paper01.Upper.GroupedParameters.survey_entropy
#print axioms Paper01.Upper.GroupedPathBudget.actual_cost
#print axioms Paper01.Upper.GroupedPathBudget.envelope_subquadratic
#print axioms Paper01.Upper.GroupedPathBudget.grouped_bounds
#print axioms Paper01.Upper.GroupedPathBudget.stage_bounds
#print axioms Paper01.Upper.GroupedPathBudget.trace_bounds
#print axioms Paper01.Upper.GroupedPathQueries.instrument_cost
#print axioms Paper01.Upper.GroupedPathQueries.instrument_leaf
#print axioms Paper01.Upper.GroupedPathQueries.stageCount
#print axioms Paper01.Upper.GroupedPrefix.data_before
#print axioms Paper01.Upper.GroupedPrefix.extend_fin
#print axioms Paper01.Upper.GroupedPrefix.groups_before
#print axioms Paper01.Upper.GroupedPrefix.rows_before
#print axioms Paper01.Upper.GroupedPrefix.rows_now
#print axioms Paper01.Upper.GroupedPrefix.tally_before
#print axioms Paper01.Upper.GroupedPrefix.validPrefix_update
#print axioms Paper01.Upper.GroupedPrefix.validPrefix_zero
#print axioms Paper01.Upper.GroupedPrivateAtom.atom_law
#print axioms Paper01.Upper.GroupedPrivateAtom.draw_observed
#print axioms Paper01.Upper.GroupedPrivateAtom.fiber
#print axioms Paper01.Upper.GroupedPrivateAtom.fiber_meas
#print axioms Paper01.Upper.GroupedPrivateAtom.survey_spec
#print axioms Paper01.Upper.GroupedPrivateMain.failure_le
#print axioms Paper01.Upper.GroupedPrivateMain.outcome_law
#print axioms Paper01.Upper.GroupedPrivateMain.stage_atom
#print axioms Paper01.Upper.GroupedPrivateMain.success_probability
#print axioms Paper01.Upper.GroupedPrivateTrial.path_atom
#print axioms Paper01.Upper.GroupedPrivateTrial.stage_atom
#print axioms Paper01.Upper.GroupedQueryUpper.public_solver
#print axioms Paper01.Upper.GroupedReadState.advance_eq
#print axioms Paper01.Upper.GroupedReadState.extend_obs
#print axioms Paper01.Upper.GroupedReadState.groups_eq
#print axioms Paper01.Upper.GroupedReadState.obs_zero
#print axioms Paper01.Upper.GroupedReadState.pathReply_eq
#print axioms Paper01.Upper.GroupedReadState.rowsAfter_agree
#print axioms Paper01.Upper.GroupedReadState.rowsAfter_eq
#print axioms Paper01.Upper.GroupedRoundQueries.batch_count
#print axioms Paper01.Upper.GroupedRoundQueries.mem_cover
#print axioms Paper01.Upper.GroupedRoundQueries.mem_empirical
#print axioms Paper01.Upper.GroupedRoundQueries.mem_survey
#print axioms Paper01.Upper.GroupedRoundQueries.query_count
#print axioms Paper01.Upper.GroupedRowDraw.cover_of_not_bad
#print axioms Paper01.Upper.GroupedRowDraw.covers_full
#print axioms Paper01.Upper.GroupedRowDraw.group_failure
#print axioms Paper01.Upper.GroupedRowDraw.readRows_card
#print axioms Paper01.Upper.GroupedRowDraw.readRows_min
#print axioms Paper01.Upper.GroupedRowDraw.readRows_subset
#print axioms Paper01.Upper.GroupedRowDraw.weight_nonneg
#print axioms Paper01.Upper.GroupedRowDraw.weight_total
#print axioms Paper01.Upper.GroupedSafeTrial.actual_output_finite
#print axioms Paper01.Upper.GroupedSafeTrial.safe_and_cover
#print axioms Paper01.Upper.GroupedSeedStage.answer_eq
#print axioms Paper01.Upper.GroupedSeedStage.cost
#print axioms Paper01.Upper.GroupedSeedStage.next
#print axioms Paper01.Upper.GroupedSeedStage.queries_eq
#print axioms Paper01.Upper.GroupedSeedStage.same
#print axioms Paper01.Upper.GroupedSeedStage.slot_count
#print axioms Paper01.Upper.GroupedSingleton.accurate
#print axioms Paper01.Upper.GroupedSingleton.exact_output
#print axioms Paper01.Upper.GroupedSingleton.read_once
#print axioms Paper01.Upper.GroupedStageAnswer.answer_sound
#print axioms Paper01.Upper.GroupedStageAnswer.pathReply_sound
#print axioms Paper01.Upper.GroupedStageCompiler.causal
#print axioms Paper01.Upper.GroupedStageCompiler.compiled_stage
#print axioms Paper01.Upper.GroupedStageCompiler.cost
#print axioms Paper01.Upper.GroupedStageLaw.event_mass
#print axioms Paper01.Upper.GroupedStageLaw.nonneg
#print axioms Paper01.Upper.GroupedStageLaw.path_bad_mass
#print axioms Paper01.Upper.GroupedStageLaw.total
#print axioms Paper01.Upper.GroupedSurveyCode.failure
#print axioms Paper01.Upper.GroupedSurveyCode.prob_nonneg
#print axioms Paper01.Upper.GroupedSurveyCode.prob_total
#print axioms Paper01.Upper.GroupedSurveyCode.queried_card
#print axioms Paper01.Upper.GroupedSurveyCode.readGroup_card
#print axioms Paper01.Upper.GroupedSurveyCode.readGroup_encode
#print axioms Paper01.Upper.GroupedTransition.bad_next
#print axioms Paper01.Upper.GroupedTransition.good_next
#print axioms Paper01.Upper.GroupedTransition.nonneg
#print axioms Paper01.Upper.GroupedTransition.total
#print axioms Paper01.Upper.GroupedTrial.actual_output
#print axioms Paper01.Upper.GroupedTrial.group_guarantee
#print axioms Paper01.Upper.GroupedTrial.marked_times_card
#print axioms Paper01.Upper.GroupedTrial.rows_mono
#print axioms Paper01.Upper.GroupedUniformRates.active_count
#print axioms Paper01.Upper.GroupedUniformRates.batch_budget
#print axioms Paper01.Upper.GroupedUniformRates.batch_factor_pos
#print axioms Paper01.Upper.GroupedUniformRates.entry_budget
#print axioms Paper01.Upper.HardClass.legal_is_sparse
#print axioms HiddenPath.colSupport_card
#print axioms HiddenPath.degree_two
#print axioms HiddenPath.exact_gap
#print axioms HiddenPath.falling_ok
#print axioms HiddenPath.length_pos
#print axioms HiddenPath.matrix_mem_unit
#print axioms HiddenPath.nominal_payoff
#print axioms HiddenPath.outside_colSupport
#print axioms HiddenPath.outside_rowSupport
#print axioms HiddenPath.payoff_const
#print axioms HiddenPath.payoff_mark
#print axioms HiddenPath.payoff_norm
#print axioms HiddenPath.payoff_point
#print axioms HiddenPath.payoff_sub
#print axioms HiddenPath.realPayoff_swap
#print axioms HiddenPath.real_saddle_of_hasValue
#print axioms HiddenPath.rowSupport_card
#print axioms HiddenPath.row_signed
#print axioms HiddenPath.uniform_ok
#print axioms HiddenPath.value_off
#print axioms HiddenPath.value_on
#print axioms HiddenPath.value_unique
#print axioms Paper01.Upper.hingeSlope_nonneg_of_min
#print axioms Paper01.Upper.hinge_initial_ray
#print axioms Paper01.Upper.hinge_sum_initial_ray
#print axioms Paper01.HingeRational.constraints_iff
#print axioms Paper01.HingeRational.linear_value
#print axioms Paper01.HingeRational.rational_hinge_min
#print axioms Paper01.HingeRational.value_cast
#print axioms Paper01.InitialRows.full_survey
#print axioms Paper01.InitialRows.initial_card
#print axioms Paper01.InitialRows.initial_good_probability
#print axioms Paper01.InitialRows.sampled_mem
#print axioms Paper01.Upper.IntervalQueryProtocol.assemble
#print axioms Paper01.Upper.IntervalQueryProtocol.valid_pack
#print axioms Paper01.Upper.IntervalQueryProtocol.visited_width
#print axioms Paper01.Upper.IntervalSolver.bounds_value
#print axioms Paper01.Upper.IntervalSolver.least_stop
#print axioms Paper01.Upper.IntervalSolver.mean_const
#print axioms Paper01.Upper.IntervalSolver.mean_mono
#print axioms Paper01.Upper.IntervalSolver.mean_swap
#print axioms Paper01.Upper.IntervalSolver.output_guarantee
#print axioms Paper01.Upper.IntervalSolver.run_correct
#print axioms Paper01.Upper.IntervalSolver.run_sound
#print axioms Paper01.Upper.IntervalSolver.run_width
#print axioms Paper01.Upper.IntervalSolver.sound_initial
#print axioms Paper01.Upper.IntervalSolver.stopped_solver
#print axioms Paper01.Upper.IntervalSolver.update_sound
#print axioms Paper01.Upper.IntervalSolver.update_width
#print axioms Paper01.Upper.IntervalSolver.weak_duality
#print axioms Paper01.Upper.InverseMix.ceil_trials
#print axioms Paper01.Upper.InverseMix.dense_trial
#print axioms Paper01.Upper.InverseMix.dense_trial_mixture
#print axioms Paper01.Upper.InverseMix.harmonic
#print axioms Paper01.Upper.InverseMix.inverseWeight_simplex
#print axioms Paper01.Upper.InverseMix.inverse_average
#print axioms Paper01.Upper.InverseMix.inverse_total_pos
#print axioms Paper01.Upper.InverseMix.multi_mark_parameters
#print axioms Paper01.Upper.InverseMix.rowPay_mixture
#print axioms Paper01.Upper.InverseMix.simplex_mixture
#print axioms Paper01.Upper.InverseMix.single_mark_parameters
#print axioms Paper01.Upper.InverseMix.trial_parameters
#print axioms Paper01.Upper.LasVegasActual.adjusted_range
#print axioms Paper01.Upper.LasVegasActual.always_correct
#print axioms Paper01.Upper.LasVegasActual.expectation_bound
#print axioms Paper01.Upper.LasVegasActual.expected_table_charge
#print axioms Paper01.Upper.LasVegasActual.inner_reliable
#print axioms Paper01.Upper.LasVegasActual.zeta_range
#print axioms Paper01.Upper.LasVegasEntries.batch_bound
#print axioms Paper01.Upper.LasVegasEntries.checkTrace_entries
#print axioms Paper01.Upper.LasVegasEntries.checkTrace_length
#print axioms Paper01.Upper.LasVegasEntries.checkWork_bound
#print axioms Paper01.Upper.LasVegasEntries.expected_entries_bound
#print axioms Paper01.Upper.LasVegasEntries.runCharge_bound
#print axioms Paper01.Upper.LasVegasRates.stage_cost
#print axioms Paper01.Upper.LasVegasRates.total_cost
#print axioms Paper01.ManuscriptBudgets.exponent_example
#print axioms Paper01.ManuscriptBudgets.sparse_varying
#print axioms Paper01.ManuscriptIdentities.ordinary_iff
#print axioms Paper01.ManuscriptIdentities.regret_identity
#print axioms Paper01.ManuscriptMixing.diagonal_family
#print axioms Paper01.ManuscriptMixing.five_by_five
#print axioms Paper01.ManuscriptMixing.gap_formula
#print axioms Paper01.ManuscriptMixing.inverse_optimal
#print axioms Paper01.ManuscriptMixing.total_excess
#print axioms Paper01.Full.ManuscriptSampleSizes.actual_columns
#print axioms Paper01.Full.ManuscriptSampleSizes.columns
#print axioms Paper01.Full.ManuscriptSampleSizes.empirical
#print axioms Paper01.Full.ManuscriptSampleSizes.fixed_columns
#print axioms Paper01.Full.ManuscriptSampleSizes.rows
#print axioms Paper01.Upper.MarkCounts.binomial_lt_one
#print axioms Paper01.Upper.MarkCounts.cutoff_exponent
#print axioms Paper01.Upper.MarkCounts.zero_at_cutoff
#print axioms Paper01.NearAsymptotics.eventual_query_lower
#print axioms Paper01.NearAsymptotics.eventual_sizes
#print axioms Paper01.NearAsymptotics.from_capped_budget
#print axioms Paper01.NearAsymptotics.penultimate_grows
#print axioms Paper01.NearAsymptotics.ratio
#print axioms Paper01.NearAsymptotics.search_tail
#print axioms Paper01.NearAsymptotics.size_last
#print axioms Paper01.NearAsymptotics.size_le_dimension
#print axioms Paper01.NearAsymptotics.size_pos
#print axioms Paper01.NearAsymptotics.size_zero
#print axioms Paper01.NearBoards.separated
#print axioms Paper01.NearBoards.Thresholds.layer
#print axioms Paper01.NearBoards.Thresholds.mono
#print axioms Paper01.NearBoards.binary
#print axioms Paper01.NearBoards.board_eq
#print axioms Paper01.NearBoards.unit
#print axioms Paper01.Near.Ceil.batches
#print axioms Paper01.Near.Ceil.examples_at_one_percent
#print axioms Paper01.Near.Ceil.forBatches_real
#print axioms Paper01.Near.Ceil.precision
#print axioms Paper01.Near.Ceil.sqrt_batches
#print axioms Paper01.NearExpected.transfer
#print axioms Paper01.NearExpectedModel.for_fixed_depth
#print axioms Paper01.NearExpectedRates.conclude
#print axioms Paper01.NearExpectedRates.eventually_dimension
#print axioms Paper01.NearMain.examples_one_percent
#print axioms Paper01.NearMain.fixed_depth
#print axioms Paper01.NearMain.nearlinear_batches
#print axioms Paper01.NearMain.specified_batches
#print axioms Paper01.NearMain.square_root_batch_cost
#print axioms Paper01.NearMain.strong_real_batches
#print axioms Paper01.NearOracle.eq_of_safe
#print axioms Paper01.NearPolylog.polylog_nearlinear
#print axioms Paper01.NearSimulation.inverse_eq
#print axioms Paper01.NearSimulation.inverse_lt_iff
#print axioms Paper01.NearSimulation.prefixKey_eq
#print axioms Paper01.NearRates.forced
#print axioms Paper01.NearRates.ordinary_batches
#print axioms Paper01.NearRates.power
#print axioms Paper01.NearRates.small
#print axioms Paper01.NearRates.strong_batches
#print axioms Paper01.NearRates.strong_power
#print axioms Paper01.NearRates.weaken_power
#print axioms Paper01.NearRisk.hard_gap
#print axioms Paper01.NearRisk.hard_ordinary
#print axioms Paper01.NearRisk.hard_value
#print axioms Paper01.NearRiskCore.bit_bound
#print axioms Paper01.NearRiskCore.search_bound
#print axioms Paper01.NearRisk.agrees
#print axioms Paper01.NearRisk.risk_trace
#print axioms Paper01.NearSampling.cell_count
#print axioms Paper01.NearSampling.terminal_count
#print axioms Paper01.NearSampling.terminal_world_count
#print axioms Paper01.NearSampling.keyed_count
#print axioms Paper01.NearSamplingColumns.joint_count
#print axioms Paper01.NearSamplingColumns.lower_card
#print axioms Paper01.NearSamplingColumns.mem_lower
#print axioms Paper01.NearSamplingColumns.mem_upper
#print axioms Paper01.NearSamplingColumns.next_uniform
#print axioms Paper01.NearSamplingColumns.remaining_card
#print axioms Paper01.NearSamplingColumns.remaining_upper
#print axioms Paper01.NearSamplingColumns.terminal_heavy
#print axioms Paper01.NearSamplingColumns.terminal_uniform
#print axioms Paper01.NearSamplingNested.equal_counts
#print axioms Paper01.NearSamplingNested.exact_count
#print axioms Paper01.NearSamplingNested.history_count
#print axioms Paper01.NearSamplingNested.nested_prefix_count
#print axioms Paper01.NearSamplingRows.card_pos
#print axioms Paper01.NearSamplingRows.future_row_bound
#print axioms Paper01.NearSamplingRows.future_row_ratio
#print axioms Paper01.NearSamplingRows.mem_fiber
#print axioms Paper01.NearSamplingRows.mem_prefix
#print axioms Paper01.NearSamplingRows.mem_rowRanks
#print axioms Paper01.NearSamplingRows.prefix_card
#print axioms Paper01.NearSamplingRows.prefix_card_le
#print axioms Paper01.NearSamplingRows.rowRanks_card
#print axioms Paper01.NearSamplingRows.row_bound
#print axioms Paper01.NearSamplingRows.row_exact
#print axioms Paper01.NearSamplingRows.rows_bound
#print axioms Paper01.NearSimulation.answer_from_prefix
#print axioms Paper01.NearSimulation.run_actual_eq_of_no_region
#print axioms Paper01.NearSimulation.same_simulated_prefix
#print axioms Paper01.NearSimulation.simulated_cost
#print axioms Paper01.NearSimulation.visible_batches
#print axioms Paper01.NearBoards.strong_value
#print axioms Paper01.NearUnion.adaptive_union
#print axioms Paper01.NearBoards.gap_mass
#print axioms Paper01.NearBoards.ordinary_mass
#print axioms Paper01.NearBoards.terminal_of_rows
#print axioms Paper01.NearBoards.weak_terminal
#print axioms Paper01.NearBoards.weak_value
#print axioms Paper01.NearBoards.weak_response_identities
#print axioms Paper01.Upper.OriginalQueryUpper.sparse_query_upper
#print axioms Paper01.Upper.OriginalStageCost.initial_count
#print axioms Paper01.Upper.OriginalStageCost.raw_bound
#print axioms Paper01.Upper.OriginalStageProtocol.causal
#print axioms Paper01.Upper.OriginalStageProtocol.decoded_answer
#print axioms Paper01.Upper.OriginalStageProtocol.initial_causal
#print axioms Paper01.Upper.OutputMatch.certified_value
#print axioms Paper01.Upper.OutputMatch.fullGap_implies_ordinary
#print axioms Paper01.Upper.OutputMatch.passes_both_tests
#print axioms Paper01.PathCollision.batch_on_key
#print axioms Paper01.PathCollision.edge_remaining
#print axioms Paper01.PathCollision.key_eq
#print axioms Paper01.PathCollision.unseen_count
#print axioms Paper01.PathCollision.unseen_label
#print axioms Paper01.Path.answer_eq_of_no_unseen
#print axioms Paper01.Path.same_history_unless_unseen
#print axioms Paper01.Path.same_simulated_prefix
#print axioms Paper01.Path.unseen_endpoints
#print axioms Paper01.Path.exists_reps_of_placements
#print axioms Paper01.Path.oracle_degree_two
#print axioms Paper01.Path.oracle_entry_mem
#print axioms Paper01.Path.oracle_eq_labeled
#print axioms Paper01.Path.oracle_exact_gap
#print axioms Paper01.Path.oracle_exact_of_placements
#print axioms Paper01.Path.rowAt_last
#print axioms Paper01.PrecisionBudget.budget_le_power_log
#print axioms Paper01.PrecisionBudget.power_log_subquadratic
#print axioms Paper01.PrecisionBudget.varying_precision_subquadratic
#print axioms Paper01.ProductBad.conditional_pair
#print axioms Paper01.ProductBad.union_bound
#print axioms Paper01.PathCollision.hard_bit_value
#print axioms Paper01.PathCollision.path_family_facts
#print axioms Paper01.PathCollision.world_reps
#print axioms Paper01.RandomTransfer.average_after_capping
#print axioms Paper01.Upper.RandomizedCompiler.compile
#print axioms Paper01.RationalCenters.dense_domain
#print axioms Paper01.RationalCenters.domain_iff
#print axioms Paper01.RationalCenters.feasible_rational_point
#print axioms Paper01.RationalCenters.mass_lower_slack
#print axioms Paper01.RationalCenters.mass_upper_slack
#print axioms Paper01.RationalCenters.nonneg_slack
#print axioms Paper01.RationalCenters.physical_slack
#print axioms Paper01.RationalCenters.sparse_domain
#print axioms Paper01.RationalCenters.virtual_domain_iff
#print axioms Paper01.RationalCenters.center_on_observed_rows
#print axioms Paper01.RationalCenters.dense_center
#print axioms Paper01.RationalCenters.selectQ_spec
#print axioms Paper01.RationalCenters.sparse_center
#print axioms Paper01.RationalCenters.sparse_virtual_center
#print axioms Paper01.RationalDenseCharge.chosen_spec
#print axioms Paper01.RationalDenseCharge.known_rows
#print axioms Paper01.RationalDenseCharge.total_charge
#print axioms Paper01.RationalFaceTest.finite_tests
#print axioms Paper01.Upper.RationalGame.rational_saddle
#print axioms Paper01.RationalLP.positive_retraction
#print axioms Paper01.RationalLP.rational_minimizer
#print axioms Paper01.RationalLP.rational_same_face
#print axioms Paper01.RationalRestricted.local_solve
#print axioms Paper01.RationalRestricted.on_observed_rows
#print axioms Paper01.RationalRestricted.on_polyhedron
#print axioms Paper01.RationalTestGame.solve
#print axioms Paper01.RationalCenters.actual_thresholds
#print axioms Paper01.RationalCenters.rational_endpoints
#print axioms Paper01.Upper.Baseline.RealSparse.normalized
#print axioms HiddenPathRelabel.decode_eq_iff_of_ne
#print axioms HiddenPathRelabel.decode_rep
#print axioms HiddenPathRelabel.decode_surjective
#print axioms HiddenPathRelabel.decode_unrepresented
#print axioms HiddenPathRelabel.hasValue_pullback
#print axioms HiddenPathRelabel.labeled_exact_gap
#print axioms HiddenPathRelabel.liftMass_expect
#print axioms HiddenPathRelabel.liftMass_nonneg
#print axioms HiddenPathRelabel.liftMass_total
#print axioms HiddenPathRelabel.lift_pure_tests
#print axioms Paper01.Upper.RestrictedSolve.dot_combo
#print axioms Paper01.Upper.RestrictedSolve.dot_continuous
#print axioms Paper01.Upper.RestrictedSolve.feasible_compact
#print axioms Paper01.Upper.RestrictedSolve.feasible_convex
#print axioms Paper01.Upper.RestrictedSolve.local_solve
#print axioms Paper01.Upper.RestrictedSolve.observed_problem
#print axioms Paper01.Upper.RestrictedSolve.pick_agrees
#print axioms Paper01.Upper.RestrictedSolve.pick_local
#print axioms Paper01.Upper.RestrictedSolve.solve
#print axioms HiddenPath.RoundBound.batches_for_precision
#print axioms HiddenPath.RoundBound.incompatible
#print axioms HiddenPath.RoundBound.quadratic_of_path_bound
#print axioms HiddenPath.RoundBound.subquadratic_batch_order
#print axioms Paper01.RowSampling.row_sampling_ceiling
#print axioms Paper01.RowSampling.row_sampling_lemma
#print axioms Paper01.RowSampling.uniform_mass
#print axioms Paper01.RowSampling.uniform_total
#print axioms Paper01.Upper.RowSelector.early_row
#print axioms Paper01.Upper.RowSelector.extend_dot
#print axioms Paper01.Upper.RowSelector.extend_outside
#print axioms Paper01.Upper.RowSelector.extend_total
#print axioms Paper01.Upper.RowSelector.rowPick_agrees
#print axioms Paper01.SamplingHit.any_miss_le
#print axioms Paper01.SamplingHit.any_miss_le_failure
#print axioms Paper01.SamplingHit.drawWeight_total
#print axioms Paper01.SamplingHit.mem_miss
#print axioms Paper01.SamplingHit.miss_exact
#print axioms Paper01.SamplingNet.coordinate_tail
#print axioms Paper01.SamplingNet.exists_empirical_net
#print axioms Paper01.SamplingNet.exponential_budget
#print axioms Paper01.SamplingNet.finite_weight_net
#print axioms Paper01.SamplingNet.signed_net_card
#print axioms Paper01.SamplingNet.signed_test_net
#print axioms Paper01.SamplingNet.uniform_tail
#print axioms Paper01.SamplingNet.uniform_tail_of_log_budget
#print axioms Paper01.DenseSampling.column_sample_weights
#print axioms Paper01.DenseSampling.weights_of_dual_tests
#print axioms Paper01.SamplingWeights.exact_event_mass
#print axioms Paper01.SamplingWeights.finite_weight_tail
#print axioms Paper01.PathCollision.real_heavy_count_le
#print axioms Paper01.PathCollision.simulated_heavy_count
#print axioms Paper01.PathCollision.search_fraction_le
#print axioms Paper01.SearchLower.massFloor_pos
#print axioms Paper01.SearchLower.randomized_search_lower
#print axioms Paper01.SearchLower.sufficient_size
#print axioms Paper01.PathCollision.search_terminal_mass
#print axioms Paper01.SearchQueryModel.search_batch_order
#print axioms Paper01.SearchQueryModel.search_query_lower
#print axioms HiddenPath.Search.guaranteed_payoff
#print axioms HiddenPath.Search.heavy_candidate_fraction
#print axioms HiddenPath.Search.labeled_terminal_mass
#print axioms HiddenPath.Search.mean_const
#print axioms HiddenPath.Search.mean_groupBy
#print axioms HiddenPath.Search.mean_lift
#print axioms HiddenPath.Search.mean_mono
#print axioms HiddenPath.Search.mean_swap
#print axioms HiddenPath.Search.ordinary_groupBy
#print axioms HiddenPath.Search.terminal_mass
#print axioms HiddenPath.Search.uniform_test_mixed
#print axioms HiddenPath.Search.uniform_test_pure
#print axioms Paper01.Upper.SeededStages.causal
#print axioms Paper01.Upper.SeededStages.raw_bound
#print axioms Paper01.Upper.SeededStages.span_eq
#print axioms Paper01.Upper.SparseRun.fullTest_correct
#print axioms Paper01.Upper.SparseRun.sparseStage_correct
#print axioms Paper01.Upper.SparseRun.test_correct
#print axioms Paper01.Upper.SparseRun.topChoice_ok
#print axioms Paper01.Upper.Baseline.amplitude
#print axioms Paper01.Upper.Baseline.colBase_eq
#print axioms Paper01.Upper.Baseline.column_spread
#print axioms Paper01.Upper.Baseline.fixed_batch
#print axioms Paper01.Upper.Baseline.local_reads
#print axioms Paper01.Upper.Baseline.majority_congr
#print axioms Paper01.Upper.Baseline.majority_eq
#print axioms Paper01.Upper.Baseline.majority_of_bad
#print axioms Paper01.Upper.Baseline.query_batch_cost
#print axioms Paper01.Upper.Baseline.recover
#print axioms Paper01.Upper.Baseline.rowBase_eq
#print axioms Paper01.Upper.SparseCost.batch_card
#print axioms Paper01.Upper.SparseCost.cache_identity
#print axioms Paper01.Upper.SparseCost.cache_le_raw
#print axioms Paper01.Upper.SparseCost.cache_le_square
#print axioms Paper01.Upper.SparseCost.neighbor_observable
#print axioms Paper01.Upper.SparseCost.neighbors_card
#print axioms Paper01.Upper.SparseCost.raw_trial
#print axioms Paper01.Upper.SparseCost.requests_length
#print axioms Paper01.Upper.SparseCost.round_cells
#print axioms Paper01.Upper.SparseCost.trial
#print axioms Paper01.Upper.SparseCostScale.all_stages
#print axioms Paper01.Upper.SparseCostScale.baseline_reads_le
#print axioms Paper01.Upper.SparseCostScale.costEnvelope_le
#print axioms Paper01.Upper.SparseCostScale.fallback_le
#print axioms Paper01.Upper.SparseCostScale.stageQueries_le
#print axioms Paper01.Upper.SparseDual.empty_row
#print axioms Paper01.Upper.SparseDual.mix_substitutes
#print axioms Paper01.Upper.SparseDual.rowPick_local
#print axioms Paper01.Upper.SparseDual.rowPick_spec
#print axioms Paper01.Upper.SparseExample.scheduled_batches_one_percent
#print axioms Paper01.Upper.SparseExample.stages_one_percent
#print axioms Paper01.SparseMass.exists_sparse_center
#print axioms Paper01.SparseMass.feasible_antitone
#print axioms Paper01.SparseMass.feasible_compact
#print axioms Paper01.SparseMass.feasible_convex
#print axioms Paper01.SparseMass.remaining_antitone
#print axioms Paper01.SparseMass.removed_disjoint
#print axioms Paper01.SparseMass.trace_charge_le_one
#print axioms Paper01.Upper.SparseInput.baseline_cost
#print axioms Paper01.Upper.SparseInput.decoded_entry
#print axioms Paper01.Upper.SparseInput.decoded_facts
#print axioms Paper01.Upper.SparseInput.decoded_local
#print axioms Paper01.Upper.SparseInput.lines_card
#print axioms Paper01.Upper.SparseInput.stage_correct
#print axioms Paper01.Upper.SparseInput.stage_eq
#print axioms Paper01.Upper.SparseOuter.baselineCells_card
#print axioms Paper01.Upper.SparseOuter.original_upper
#print axioms Paper01.Upper.SparseRun.Problem.advance_from_answers
#print axioms Paper01.Upper.SparseRun.Problem.askCols_is_batch
#print axioms Paper01.Upper.SparseRun.Problem.askRows_is_neighbors
#print axioms Paper01.Upper.SparseRun.Problem.fill_K
#print axioms Paper01.Upper.SparseRun.Problem.fill_choice
#print axioms Paper01.SparseMass.charge_le_removed
#print axioms Paper01.SparseMass.total_charge_le_one
#print axioms Paper01.Upper.SparseMatching.lower_for_original_class
#print axioms Paper01.Upper.SparseMatching.square_root_matching
#print axioms Paper01.Upper.SparsePayoff.sparse_column_certificate
#print axioms Paper01.Upper.SparsePayoff.sparse_output_certificate
#print axioms Paper01.Upper.SparsePayoff.sparse_parameters
#print axioms Paper01.Upper.SparseOuter.compose
#print axioms Paper01.Upper.SparseOuter.opening_error
#print axioms Paper01.Upper.SparseOuter.reply_good
#print axioms Paper01.Upper.SparseOuter.trace_length
#print axioms Paper01.Upper.SparseOuter.trace_raw
#print axioms Paper01.Upper.SparsePayoff.available_of_unread
#print axioms Paper01.Upper.SparsePayoff.available_succ
#print axioms Paper01.Upper.SparsePayoff.charge_card_le_one
#print axioms Paper01.Upper.SparsePayoff.charge_unique
#print axioms Paper01.Upper.SparsePayoff.earlier_batch_of_not_available
#print axioms Paper01.Upper.SparsePayoff.mem_available
#print axioms Paper01.Upper.SparsePayoff.row_payoff
#print axioms Paper01.Upper.SparsePrivateWitness.attained_cap
#print axioms Paper01.Upper.SparsePrivateWitness.common_witness
#print axioms Paper01.Upper.SparseProtocol.answer_correct
#print axioms Paper01.Upper.SparseProtocol.instance_entry
#print axioms Paper01.Upper.SparseProtocol.stageCausal
#print axioms Paper01.Upper.SparseProtocol.full_branch_count
#print axioms Paper01.Upper.SparseProtocol.plan_raw_bound
#print axioms Paper01.Upper.SparseProtocol.plan_stage_scale
#print axioms Paper01.Upper.SparseRates.batch_rate
#print axioms Paper01.Upper.SparseRates.capped_entries_subquadratic
#print axioms Paper01.Upper.SparseRates.entries_subquadratic
#print axioms Paper01.Upper.SparseRates.entry_rate
#print axioms Paper01.Upper.SparseRates.positive_constants
#print axioms Paper01.Upper.SparseRun.Problem.active_mono
#print axioms Paper01.Upper.SparseRun.Problem.batch_eq
#print axioms Paper01.Upper.SparseRun.Problem.choice_spec
#print axioms Paper01.Upper.SparseRun.Problem.cols_available
#print axioms Paper01.Upper.SparseRun.Problem.cols_remaining
#print axioms Paper01.Upper.SparseRun.Problem.rows_read
#print axioms Paper01.Upper.SparseRun.Problem.run_constraints
#print axioms Paper01.Upper.SparseRun.Problem.run_mass
#print axioms Paper01.Upper.SparseRun.K_eq_known_rows
#print axioms Paper01.Upper.SparseRun.Problem.schedule_cols
#print axioms Paper01.Upper.SparseRun.Problem.schedule_initial
#print axioms Paper01.Upper.SparseRun.Problem.schedule_rows
#print axioms Paper01.Upper.SparseRun.batch_eq_known_rows
#print axioms Paper01.Upper.SparseRun.candidate_eq_of_prior
#print axioms Paper01.Upper.SparseRun.choice_eq_known_rows
#print axioms Paper01.Upper.SparseRun.known_state_of_prior
#print axioms Paper01.Upper.SparseRun.mem_colCells
#print axioms Paper01.Upper.SparseRun.mem_rowCells
#print axioms Paper01.Upper.SparseRun.prior_mono
#print axioms Paper01.Upper.SparseRun.restricted_game_eq_of_prior
#print axioms Paper01.Upper.SparseRun.rowAnswers_eq
#print axioms Paper01.Upper.SparseRun.schedule_eq_of_prior
#print axioms Paper01.Upper.SparseScheduleCost.alternating_count
#print axioms Paper01.Upper.SparseScheduleCost.operational_cached
#print axioms Paper01.Upper.SparseScheduleCost.operational_raw
#print axioms Paper01.Upper.SparseScheduleCost.paired_sum
#print axioms Paper01.Upper.SparseScheduleCost.raw_schedule_upper
#print axioms Paper01.Upper.SparseScheduleCost.schedule_count
#print axioms Paper01.Upper.SparseScheduleCost.sum_observed_le
#print axioms Paper01.Upper.SparsePayoff.mixOutput_prefix
#print axioms Paper01.Upper.SparseRun.test_eq_of_prior
#print axioms Paper01.Upper.SparseOuter.gives_of_correct
#print axioms Paper01.Upper.SparseOuter.sparse_upper
#print axioms Paper01.Upper.SparseOuter.trialEntries
#print axioms Paper01.Upper.SparseOuter.trialLength
#print axioms Paper01.Upper.StageBudget.active
#print axioms Paper01.Upper.StageBudget.inv_sqrt_one_le
#print axioms Paper01.Upper.StageBudget.rounded_batch_bound
#print axioms Paper01.Upper.StageBudget.stopped
#print axioms Paper01.Upper.StageBudget.total_budget
#print axioms Paper01.Upper.StageBudget.trialBatches_le
#print axioms Paper01.Upper.StageBudget.update_width
#print axioms Paper01.Upper.StageBudget.width_pos
#print axioms Paper01.Upper.StageBudget.width_succ
#print axioms HiddenPath.Search.heavy_terminal_fiber_count
#print axioms Paper01.Full.ThresholdCounts.antitone
#print axioms Paper01.Full.ThresholdCounts.at_most
#print axioms Paper01.Full.ThresholdCounts.constant_levels
#print axioms Paper01.Upper.TrialPaths.absorbing
#print axioms Paper01.Upper.TrialPaths.event_eq
#print axioms Paper01.Upper.TrialPaths.nonneg
#print axioms Paper01.Upper.TrialPaths.path_sum_succ
#print axioms Paper01.Upper.TrialPaths.total
#print axioms Paper01.Upper.TrialTree.first_failure
#print axioms Paper01.Upper.TrialTree.in_unit
#print axioms HiddenPath.Truncation.path_length_for_precision
#print axioms HiddenPath.Truncation.probability_over_cap
#print axioms HiddenPath.Truncation.quadratic_lower_bound
#print axioms HiddenPath.Truncation.retained_success
#print axioms Paper01.Upper.UniformBlocks.adaptive_block
#print axioms Paper01.Upper.UniformBlocks.block_event
#print axioms Paper01.Upper.UniformBlocks.drawBlock_spec
#print axioms Paper01.Upper.UniformBlocks.measurable_by_history
#print axioms Lean01.UniformCompletion.completionEquiv_apply_unseen
#print axioms Lean01.UniformCompletion.filter_wholeFiber_card
#print axioms Lean01.UniformCompletion.full_batch_count
#print axioms Lean01.UniformCompletion.full_cell_count
#print axioms Lean01.UniformCompletion.full_cell_exact
#print axioms Lean01.UniformCompletion.full_row_count
#print axioms Lean01.UniformCompletion.labelAfter_spec
#print axioms Lean01.UniformCompletion.remainingQueries_card_le
#print axioms Paper01.Upper.UniformTree.event_law
#print axioms Paper01.Upper.UniformTreePath.leaf_path
#print axioms Paper01.Upper.UniformTreePath.path_law
#print axioms Paper01.Upper.UniformTriple.atom_law
#print axioms Paper01.Upper.UniformTriple.block_atom
#print axioms Paper01.Upper.UniformTriple.fiber
#print axioms Paper01.Upper.UniformTriple.measurable_sample
#print axioms Paper01.ValueQueryModel.value_batch_order
#print axioms Paper01.ValueQueryModel.value_query_lower
#print axioms Paper01.Upper.VaryingReplay.split_replay
#print axioms Paper01.Upper.VaryingSeed.event_law
#print axioms Paper01.Upper.VaryingTree.first_failure
#print axioms Paper01.Upper.VaryingTree.in_unit
#print axioms Paper01.Upper.VaryingTree.total
#print axioms Paper01.Upper.VirtualRow.redistribute_secures
#print axioms Paper01.Upper.VirtualRow.redistribute_strategy
#print axioms Paper01.Upper.VirtualRow.replace_column
#print axioms Paper01.Upper.VirtualRow.top_rows_threshold
#print axioms Paper01.Upper.VirtualRow.uniform_nonneg
#print axioms Paper01.Upper.VirtualRow.uniform_payoff
#print axioms Paper01.Upper.VirtualRow.uniform_sum
#print axioms Paper01.Upper.ZeroError.certificate_sound
#print axioms Paper01.Upper.ZeroError.empirical_accept
#print axioms Paper01.Upper.ZeroError.exact_pair
#print axioms Paper01.Upper.ZeroError.fallback_gap
#print axioms Paper01.Upper.ZeroError.observed_lines_suffice
#print axioms Paper01.Upper.ZeroError.verify_always_correct
#print axioms Paper01.Upper.ZeroError.backup_conditional
#print axioms Paper01.Upper.ZeroError.backup_surcharge
#print axioms Paper01.Upper.ZeroError.checkBatch_card
#print axioms Paper01.Upper.ZeroError.empirical_bad_prob
#print axioms Paper01.Upper.ZeroError.empirical_mean
#print axioms Paper01.Upper.ZeroError.empirical_support
#print axioms Paper01.Upper.ZeroError.expected_backup
#print axioms Paper01.Upper.ZeroError.verification_query_local
#print axioms Paper01.Upper.ZeroError.verifier_sample_budget
#print axioms Paper01.Upper.ZeroPublicCausal.answer_correct
#print axioms Paper01.Upper.ZeroPublicCausal.check_causal
#print axioms Paper01.Upper.ZeroPublicCausal.check_cost
#print axioms Paper01.Upper.ZeroPublicCausal.compiled
#print axioms Paper01.Upper.ZeroPublicCausal.plan_causal
#print axioms Paper01.Upper.ZeroPublicCausal.plan_cost
#print axioms Paper01.Upper.ZeroPublicFinal.integrable_count
#print axioms Paper01.Upper.ZeroPublicFinal.public_solver
#print axioms Paper01.Upper.ZeroPublicMeas.joint_event
#print axioms Paper01.Upper.ZeroPublicMeas.plan_event
#print axioms Paper01.Upper.ZeroPublicMeas.seen_measurable
#print axioms Paper01.Upper.ZeroPublicProduct.bound
#print axioms Paper01.Upper.ZeroPublicProduct.cost_bound
#print axioms Paper01.Upper.ZeroPublicRisk.candidate_finite
#print axioms Paper01.Upper.ZeroPublicRisk.candidate_meas
#print axioms Paper01.Upper.ZeroPublicRisk.candidate_risk
#print axioms Paper01.Upper.ZeroPublicRisk.conditional_bound
#print axioms Paper01.Upper.ZeroPublicRisk.fallback_mass
#print axioms Paper01.Upper.ZeroPublicRisk.measurable_backup
#print axioms Paper01.Upper.ZeroPublicRisk.samplePositive
#print axioms Paper01.Upper.ZeroPublicSampler.cost_bound
#print axioms Paper01.Upper.ZeroPublicSampler.cost_integrable
#print axioms Paper01.Upper.ZeroPublicSampler.expected_cost
#print axioms Paper01.Upper.ZeroPublicSampler.integral_some
#print axioms Paper01.Upper.ZeroPublicSampler.output_event
#print axioms Paper01.Upper.ZeroPublicSampler.post_event
#print axioms Paper01.Upper.ZeroPublicSampler.reject_law
#print axioms Paper01.Upper.ZeroPublicSampler.sample_law
#print axioms Paper01.Upper.ZeroPublicSampler.sample_measurable
#print axioms Paper01.Upper.ZeroPublicSampler.split_spec
#print axioms Paper01.Upper.ZeroPublicSampler.trace_event
#print axioms Paper01.Upper.ZeroPublicScale.batchFactor_pos
#print axioms Paper01.Upper.ZeroPublicScale.batches
#print axioms Paper01.Upper.ZeroPublicScale.entries
#print axioms Paper01.Upper.ZeroPublicScale.expected_entries
#print axioms Paper01.Upper.ZeroPublicScale.queryFactor_pos
#print axioms Paper01.Upper.ZeroPublicScale.singleton_batches
#print axioms Paper01.Upper.ZeroPublicScale.singleton_entries
#print axioms Paper01.Upper.ZeroPublicScale.verification_entries
#print axioms Paper01.Upper.ZeroPublicSchedule.public_batches
#print axioms Paper01.Upper.ZeroPublicSchedule.public_entries
#print axioms Paper01.Upper.ZeroPublicSingleton.protocol
#print axioms Paper01.Upper.ZeroPublicSingleton.read_exact
#print axioms Paper01.Upper.ZeroPublicSolver.causal
#print axioms Paper01.Upper.ZeroPublicSolver.coordinate
#print axioms Paper01.Upper.ZeroPublicSolver.realized
#print axioms Paper01.Upper.ZeroPublicSolver.solver
