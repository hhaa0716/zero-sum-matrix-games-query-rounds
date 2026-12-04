import FrontFeasible

/-! Projection into the original three performance records. The cost bound
holds on every tape, and the marginal success events are separately measurable. -/
namespace Paper01.FrontUpperBridge
open Filter BinaryReduction.WholeWindow Adaptive PathCollision ValueQueryModel Upper Upper.IntervalSolver MeasureTheory
noncomputable section

/-- The already established near-linear endpoint is admissible at every
nonnegative exponent surplus, including zero itself. -/
theorem nearlinear (t : Task) (a s : ℝ) (ha : 0 ≤ a) (hs : 0 < s) (hs1 : s ≤ 1) :
    FrontRates.Feasible.{0} t a s (2*⌈1/s⌉₊+3) := by
  obtain ⟨Ω, spaces, μ, hp, q, hq, fam⟩ := BinaryReduction.WholeWindow.upper .rational t s hs hs1
  refine ⟨Ω, spaces, μ, hp, q, ?_, fam⟩
  intro ε hε
  obtain ⟨N, hN⟩ := hq ε hε
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n hn h1
  exact (hN n hn).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1) (by linarith))

/-- The low-surplus branch has a uniform absolute constant. -/
theorem nearlinear_rate (t : Task) (a s : ℝ) (ha : 0 ≤ a) (has : a ≤ s)
    (hs : 0 < s) (hs1 : s ≤ 1) :
    ∃ R : ℕ, FrontRates.Feasible.{0} t a s R ∧ (R:ℝ) ≤ 7/Real.sqrt (s * max a s) := by
  refine ⟨_,nearlinear t a s ha hs hs1,?_⟩
  rw [max_eq_right has, Real.sqrt_mul_self hs.le]
  push_cast
  have bound := (Nat.ceil_lt_add_one (show 0 ≤ 1/s by positivity)).le
  have one : (1/s)*s = 1 := div_mul_cancel₀ 1 hs.ne'
  apply (le_div_iff₀ hs).mpr
  nlinarith only [mul_le_mul_of_nonneg_right bound hs.le, one, hs1]

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
abbrev Report (n : ℕ) := State (Fin n) (Fin n)

def readTask (t : Task) (r : Report n) : Output t n :=
  match t with
  | .value => midpoint r
  | .gap => (OutputMatch.lowerModelStrategy r.row, OutputMatch.lowerModelStrategy r.col)
  | .both => (midpoint r, OutputMatch.lowerModelStrategy r.row, OutputMatch.lowerModelStrategy r.col)

def ValueOK (A : MatrixInput n) (s : ℝ) (r : Report n) : Prop :=
  |midpoint r - gameValue (fun i j => (A i j:ℝ))| ≤ s/2

def GapOK (A : MatrixInput n) (s : ℝ) (r : Report n) : Prop :=
  fullGap (fun i j => (A i j:ℝ)) r.row r.col ≤ s

variable (t : Task) (μ : Measure Ω) [IsProbabilityMeasure μ]
  (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → Report n)
  (s : ℝ) (R Q : ℕ)

/-- Joint and marginal probabilities are transferred on the same tape.
The two measurable marginal success events suffice on arbitrary coin spaces. -/
theorem algorithm_of_events
    (paidMeas : ∀ A, Allowed .rational A → Measurable (fun w => queryCount (observe ask R A w)))
    (paid : ∀ A, Allowed .rational A → ∀ w, queryCount (observe ask R A w) ≤ Q)
    (valueMeas : ∀ A, Allowed .rational A →
      MeasurableSet {w | ValueOK A s (out w (observe ask R A w))})
    (gapMeas : ∀ A, Allowed .rational A →
      MeasurableSet {w | GapOK A s (out w (observe ask R A w))})
    (joint : ∀ A, Allowed .rational A → (2/3:ℝ) ≤ μ.real
      {w | GapOK A s (out w (observe ask R A w)) ∧ ValueOK A s (out w (observe ask R A w))}) :
    HasAlgorithm (n:=n) μ .rational t s R Q := by
  refine ⟨ask,fun w tr => readTask t (out w tr),?_⟩
  intro A hA
  have I : Integrable (fun w => (queryCount (observe ask R A w):ℝ)) μ := by
    apply Integrable.of_bound ((measurable_of_countable (fun z : ℕ => (z:ℝ))).comp
      (paidMeas A hA)).aestronglyMeasurable (Q:ℝ)
    apply Filter.Eventually.of_forall
    intro w
    rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (paid A hA w)
  refine ⟨paidMeas A hA,I,?_,?_,?_⟩
  · calc
      _ ≤ ∫ _ : Ω, (Q:ℝ) ∂μ := integral_mono I (integrable_const _) (fun w => by exact Nat.cast_le.mpr (paid A hA w))
      _ = Q := by simp
  · cases t with
    | value => exact valueMeas A hA
    | gap => exact gapMeas A hA
    | both => exact (valueMeas A hA).inter (gapMeas A hA)
  · apply (joint A hA).trans (measureReal_mono ?_)
    intro w hw
    cases t with
    | value => exact hw.2
    | gap => exact hw.1
    | both => exact ⟨hw.2, hw.1⟩

/-- A discrete measurable terminal history supplies every success-event
projection, without topology or Borel assumptions on strategy outputs. -/
theorem algorithm
    (paidMeas : ∀ A, Allowed .rational A → Measurable (fun w => queryCount (observe ask R A w)))
    (paid : ∀ A, Allowed .rational A → ∀ w, queryCount (observe ask R A w) ≤ Q)
    (eventMeas : ∀ A, Allowed .rational A → ∀ p : Report n → Prop,
      MeasurableSet {w | p (out w (observe ask R A w))})
    (joint : ∀ A, Allowed .rational A → (2/3:ℝ) ≤ μ.real
      {w | GapOK A s (out w (observe ask R A w)) ∧ ValueOK A s (out w (observe ask R A w))}) :
    HasAlgorithm (n:=n) μ .rational t s R Q :=
  algorithm_of_events t μ ask out s R Q paidMeas paid (fun A h => eventMeas A h (ValueOK A s))
    (fun A h => eventMeas A h (GapOK A s)) joint

end
end Paper01.FrontUpperBridge

