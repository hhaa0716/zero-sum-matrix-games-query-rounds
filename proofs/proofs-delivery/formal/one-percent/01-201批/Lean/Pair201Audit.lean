import PairEndToEnd
import PairUniform

universe u


/- The exact original private-coin/near-linear target required by this release. -/
example :
    (∃ R : ℕ, IsLeast {b | BinaryReduction.CrossOptimal.Admissible .value (1/200) b} R ∧
      201 ≤ R ∧ R ≤ 203) ∧
    (∃ R : ℕ, IsLeast {b | BinaryReduction.CrossOptimal.Admissible .gap (1/100) b} R ∧
      201 ≤ R ∧ R ≤ 203) :=
  BinaryReduction.PairEndToEnd.one_percent


example :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ [NeZero n] (R : ℕ), R ≤ 200 →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure μ] (q : ℝ),
        (Paper01.NearModel.HasAlgorithm (n:=n) μ .value (1/200) R q ∨
         Paper01.NearModel.HasAlgorithm (n:=n) μ .gap (1/100) R q) →
         c * (n : ℝ) ^ (1 + 1/990 : ℝ) ≤ q :=
  Paper01.PairUniform.one_percent

#print axioms Paper01.FullAdaptiveUnion.adaptive_union
#print axioms Paper01.FullAdaptiveUnion.product_charge
#print axioms Paper01.GeoRectangle.cell_count
#print axioms Paper01.GeoShell.conditional
#print axioms Paper01.Geo.final_discrepancy
#print axioms Paper01.Geo.rect_early
#print axioms Paper01.Geo.shell_early
#print axioms Paper01.Geo.terminal_early
#print axioms Paper01.GuardGeometryScale.combined
#print axioms Paper01.GuardGeometryScale.final_rate
#print axioms Paper01.GuardGeometryScale.first
#print axioms Paper01.GuardGeometryScale.noise
#print axioms Paper01.GuardGeometryScale.ratios
#print axioms Paper01.GuardGeometryScale.rect
#print axioms Paper01.GuardGeometryScale.shape
#print axioms Paper01.Full201.Noise.deficient_card
#print axioms Paper01.NoiseExposure.fresh_marked_sum
#print axioms Paper01.NoiseExposure.mem_seen
#print axioms Paper01.NoiseExposure.seen_iff_of_agree_off
#print axioms Paper01.NoiseExposure.seen_le_queryCount
#print axioms Paper01.Full201.Noise.exp_le_weight
#print axioms Paper01.Full201.Noise.moment_le_exp
#print axioms Paper01.NoiseExposure.sum_fresh_marked_le
#print axioms Paper01.NoiseExposure.sum_marked_eq
#print axioms Paper01.NoiseExposure.sum_marked_le
#print axioms Paper01.NoiseFiber.coord_count
#print axioms Paper01.Full201.Noise.sum_laplace
#print axioms Paper01.Full201.Noise.bad_density
#print axioms Paper01.Full201.Noise.bad_density_hoeffding
#print axioms Paper01.Full201.Noise.bad_density_scaled
#print axioms Paper01.NoisyTerminalCharge.noisy_terminal
#print axioms Paper01.PairAdaptive.last_weak
#print axioms Paper01.PairAdaptive.same_trace_F
#print axioms Paper01.PairBase.binary
#print axioms Paper01.PairBase.mem_low
#print axioms Paper01.PairBoardFacts.gap_mass
#print axioms Paper01.PairBoardFacts.separated
#print axioms Paper01.PairBoardFacts.strong_certificate
#print axioms Paper01.PairBoardFacts.value_separation
#print axioms Paper01.PairBoardFacts.weak_value
#print axioms Paper01.PairAdaptive.agrees
#print axioms Paper01.PairDeterministic.certificates
#print axioms BinaryReduction.PairEndToEnd.excluded
#print axioms BinaryReduction.PairEndToEnd.one_percent
#print axioms BinaryReduction.PairEnvelope.dim_pos
#print axioms BinaryReduction.PairEnvelope.transfer
#print axioms BinaryReduction.PairExpected.least_window
#print axioms BinaryReduction.PairExpected.necessary
#print axioms BinaryReduction.PairExpected.no_algorithm
#print axioms BinaryReduction.PairExpected.obstruction_of_family
#print axioms Paper01.PairFinite.certificates
#print axioms Paper01.PairFiniteInput.parameters
#print axioms Paper01.PairFiniteInput.shellNested
#print axioms Paper01.NoiseExposure.earlier_fresh
#print axioms Paper01.NoiseExposure.exists_fresh_of_queried
#print axioms Paper01.PairGeneralDeterministic.certificates
#print axioms Paper01.PairCoupled.bad_cap
#print axioms Paper01.PairHiddenMass.mass_tail
#print axioms Paper01.PairAdaptive.label_risk
#print axioms Paper01.PairLabels.low_card
#print axioms Paper01.PairLabels.low_subset
#print axioms Paper01.PairLabels.zero_mem
#print axioms Paper01.PairMappedQuery.query_count
#print axioms Paper01.PairMappedQuery.restore_run
#print axioms Paper01.PairAdaptive.noise_risk
#print axioms Paper01.PairPadGame.binary
#print axioms Paper01.PairPadGame.good_iff
#print axioms Paper01.PairPadGame.project_surjective
#print axioms Paper01.PairPadTransfer.restrict
#print axioms Paper01.PairPowerExtend.bracket
#print axioms Paper01.PairPowerExtend.compare_cost
#print axioms Paper01.PairPowerExtend.extend
#print axioms Paper01.PairRiskCore.gap
#print axioms Paper01.PairRiskCore.value
#print axioms Paper01.PairRiskCore.value_disjoint
#print axioms Paper01.PairRiskCount.fiber_or
#print axioms Paper01.PairRiskCount.merge
#print axioms Paper01.PairRiskCount.ordinary
#print axioms Paper01.PairRiskCount.product_filter
#print axioms Paper01.PairScale.bounds
#print axioms Paper01.PairScale.density_ratio
#print axioms Paper01.PairScale.early
#print axioms Paper01.PairScale.first_mul
#print axioms Paper01.PairScale.last_terminal
#print axioms Paper01.PairScale.last_width
#print axioms Paper01.PairScale.mass_ratio
#print axioms Paper01.PairScale.parameters
#print axioms Paper01.PairScale.shell
#print axioms Paper01.PairScale.step_mul
#print axioms Paper01.PairScale.tail_rates
#print axioms Paper01.PairScaleLimit.capped_budget
#print axioms Paper01.PairScaleLimit.collision_tendsto
#print axioms Paper01.PairScaleLimit.density_tendsto
#print axioms Paper01.PairScaleLimit.dimensions_cofinal
#print axioms Paper01.PairScaleLimit.mass_tendsto
#print axioms Paper01.PairScaleLimit.small_errors
#print axioms Paper01.PairScaleReady.antitone
#print axioms Paper01.PairScaleReady.chernoff_le
#print axioms Paper01.PairScaleReady.choose
#print axioms Paper01.PairScaleReady.choose_any
#print axioms Paper01.PairScaleReady.core_inside
#print axioms Paper01.PairScaleReady.density_eq
#print axioms Paper01.PairScaleReady.guard_sizes
#print axioms Paper01.PairScaleReady.mass_eq
#print axioms Paper01.PairSharperGeometry.combined
#print axioms Paper01.PairSharperGeometry.core_lt
#print axioms Paper01.PairSharperGeometry.first
#print axioms Paper01.PairSharperGeometry.nested
#print axioms Paper01.PairSharperGeometry.ratios
#print axioms Paper01.PairSharperGeometry.shape
#print axioms Paper01.PairSharperHardRisk.bad_cap
#print axioms Paper01.PairSharperPointwise.certificates
#print axioms Paper01.PairSharperPointwise.power_cost
#print axioms Paper01.PairSharperScale.admissible_cost
#print axioms Paper01.PairSharperScale.density_tendsto
#print axioms Paper01.PairSharperScale.exponent
#print axioms Paper01.PairSharperScale.geometry
#print axioms Paper01.PairSharperScale.residuals
#print axioms Paper01.PairSharperScale.tails
#print axioms Paper01.PairSharperTransfer.budget_small
#print axioms Paper01.PairSharperTransfer.colors_pos
#print axioms Paper01.PairSharperTransfer.dimension_pos
#print axioms Paper01.PairSharperTransfer.lower_of_certificates
#print axioms Paper01.PairShell.last_region
#print axioms Paper01.PairShell.prefix_answer
#print axioms Paper01.PairShell.real_answer
#print axioms Paper01.PairShell.shell_answer
#print axioms Paper01.PairShell.shell_terminal
#print axioms Paper01.PairShell.sizes_self
#print axioms Paper01.PairUniform.one_percent
#print axioms Paper01.PairUniformBase.budget_nonneg
#print axioms Paper01.PairUniformBase.from_powers
#print axioms Paper01.PairAdaptive.batch_visible
#print axioms Paper01.PairAdaptive.fresh_visible
#print axioms Paper01.PairAdaptive.trace_visible
