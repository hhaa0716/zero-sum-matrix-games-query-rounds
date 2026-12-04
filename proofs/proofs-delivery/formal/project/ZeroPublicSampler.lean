import DenseUniformLaw
import LasVegasEntries

/-! The §5 post-verifier uses a new unit-uniform private seed after the
candidate has been chosen. Both samples are generated from that candidate;
their joint pushforward is its product law. -/
namespace Paper01.Upper.ZeroPublicSampler

open MeasureTheory ProbabilityTheory DenseStage IntervalSolver ZeroError LasVegasActual LasVegasEntries
open Paper01.SamplingNet UniformBlocks
open scoped Classical
noncomputable section

abbrev Draws (n k : ℕ) := (Fin k → Fin n) × (Fin k → Fin n)
abbrev CheckSeed := unitInterval × unitInterval
def independent : Measure CheckSeed := (volume : Measure unitInterval).prod volume
instance : IsProbabilityMeasure independent := by unfold independent; infer_instance

def splitSeed : unitInterval → CheckSeed := (Measure.exists_measurable_map_eq independent).choose

theorem split_spec : Measurable splitSeed ∧ (volume : Measure unitInterval).map splitSeed = independent :=
  (Measure.exists_measurable_map_eq independent).choose_spec

variable {n : ℕ} [NeZero n]

def sample (k : ℕ) : DenseOuter.State n → unitInterval → Draws n k
  | none, _ => (fun _ => 0, fun _ => 0)
  | some b, u => Prod.map (drawBlock k b.row) (drawBlock k b.col) (splitSeed u)

def pairLaw (k : ℕ) (b : IntervalSolver.State (Fin n) (Fin n)) : Measure (Draws n k) :=
  (sampleLaw (mixPMF b.row).toMeasure k).prod (sampleLaw (mixPMF b.col).toMeasure k)

theorem sample_measurable (k : ℕ) (st : DenseOuter.State n) : Measurable (sample k st) := by
  cases st with
  | none => exact measurable_const
  | some b => exact ((drawBlock_spec k b.row).1.prodMap (drawBlock_spec k b.col).1).comp split_spec.1

theorem sample_law (k : ℕ) (b : IntervalSolver.State (Fin n) (Fin n)) :
    (volume : Measure unitInterval).map (sample k (some b)) = pairLaw k b := by
  have hr := drawBlock_spec k b.row
  have hc := drawBlock_spec k b.col
  change Measure.map ((Prod.map (drawBlock k b.row) (drawBlock k b.col)) ∘ splitSeed) volume = _
  rw [←Measure.map_map (hr.1.prodMap hc.1) split_spec.1, split_spec.2, independent,
    ←Measure.map_prod_map _ _ hr.1 hc.1, hr.2, hc.2]
  rfl

def bad (A : Matrix n) (s : ℝ) {k : ℕ} (hk : 0 < k) (st : DenseOuter.State n) (u : unitInterval) :
    Prop := match st with
  | none => True
  | some b => let ab := sample k (some b) u
              s < fullGap A (empiricalMix hk ab.1) (empiricalMix hk ab.2)

/-- All predicates of the queried batches and returned profile are
measurable for a fixed candidate, without a topology on the outputs. -/
theorem post_event {k : ℕ} (st : DenseOuter.State n) (test : Draws n k → Prop) :
    MeasurableSet {u | test (sample k st u)} :=
  (sample_measurable k st) (Set.to_countable {ab | test ab}).measurableSet

theorem trace_event (A : Matrix n) (s : ℝ) {k : ℕ} (hk : 0<k) (st : DenseOuter.State n)
    (event : List (GroupedPathQueries.Batch n) → Prop) :
    MeasurableSet {u | let ab := sample k st u; event (checkTrace A s st hk ab.1 ab.2)} :=
  post_event st (fun ab => event (checkTrace A s st hk ab.1 ab.2))

theorem output_event (A : Matrix n) (s : ℝ) {k : ℕ} (hk : 0<k) (st : DenseOuter.State n)
    (event : IntervalSolver.State (Fin n) (Fin n) → Prop) :
    MeasurableSet {u | let ab := sample k st u; event (output A s k hk st ab.1 ab.2)} :=
  post_event st (fun ab => event (output A s k hk st ab.1 ab.2))

theorem reject_law (A : Matrix n) (s : ℝ) {k : ℕ} (hk : 0 < k) (st : DenseOuter.State n) :
    MeasurableSet {u | bad A s hk st u} ∧
    (volume : Measure unitInterval).real {u | bad A s hk st u} = reject A s k hk st := by
  cases st with
  | none => simp [bad, reject]
  | some b =>
    let E := {ab : Draws n k | s < fullGap A (empiricalMix hk ab.1) (empiricalMix hk ab.2)}
    have hE := E.to_countable.measurableSet
    refine ⟨(sample_measurable k (some b)) hE, ?_⟩
    change (volume : Measure unitInterval).real (sample k (some b) ⁻¹' E) = (pairLaw k b).real E
    rw [← sample_law, Measure.real, Measure.real, Measure.map_apply (sample_measurable _ _) hE]

def cost (A : Matrix n) (s : ℝ) {k : ℕ} (hk : 0<k) (st : DenseOuter.State n) (u : unitInterval) : ℝ :=
  let ab := sample k st u
  (((checkTrace A s st hk ab.1 ab.2).map Finset.card).sum : ℕ)

theorem integral_some {k : ℕ} (b : IntervalSolver.State (Fin n) (Fin n)) (f : Draws n k → ℝ) :
    (∫ u : unitInterval, f (sample k (some b) u)) = ∫ ab, f ab ∂pairLaw k b := by
  rw [← sample_law, integral_map (sample_measurable _ _).aemeasurable
    (measurable_of_finite f).aestronglyMeasurable]

theorem cost_integrable (A : Matrix n) (s : ℝ) {k : ℕ} (hk : 0<k) (st : DenseOuter.State n) :
    Integrable (cost A s hk st) (volume : Measure unitInterval) := by
  let f (ab : Draws n k) : ℝ := (((checkTrace A s st hk ab.1 ab.2).map Finset.card).sum : ℕ)
  exact ((integrable_map_measure (measurable_of_finite f).aestronglyMeasurable
    (sample_measurable k st).aemeasurable).mp Integrable.of_finite)

theorem expected_cost (A : Matrix n) (s : ℝ) {k : ℕ} (hk : 0<k) (st : DenseOuter.State n) :
    (∫ u : unitInterval, cost A s hk st u) = checkWork k st + reject A s k hk st * (n:ℝ)^2 := by
  cases st with
  | none => simp [cost, checkTrace, checkWork, reject, Finset.card_univ, pow_two]
  | some b =>
    let E := {ab : Draws n k | s < fullGap A (empiricalMix hk ab.1) (empiricalMix hk ab.2)}
    let lines (ab : Draws n k) : ℝ := (checkBatch ab.1 ab.2).card
    let backup := E.indicator (fun _ => (n:ℝ)^2)
    have point (ab : Draws n k) :
        (((checkTrace A s (some b) hk ab.1 ab.2).map Finset.card).sum : ℝ) =
          lines ab + backup ab := by
      rw [checkTrace_entries]
      by_cases h : ab ∈ E
      · change s < fullGap A (empiricalMix hk ab.1) (empiricalMix hk ab.2) at h
        simp [lines, backup, E, h]
      · change ¬s < fullGap A (empiricalMix hk ab.1) (empiricalMix hk ab.2) at h
        simp [lines, backup, E, h]
    calc
      _ = ∫ ab, (((checkTrace A s (some b) hk ab.1 ab.2).map Finset.card).sum : ℝ) ∂pairLaw k b :=
        integral_some b _
      _ = ∫ ab, lines ab + backup ab ∂pairLaw k b := by simp_rw [point]
      _ = _ := by
        have : IsProbabilityMeasure (pairLaw k b) := by unfold pairLaw sampleLaw; infer_instance
        rw [integral_add (Integrable.of_finite (f := lines)) (Integrable.of_finite (f := backup))]
        exact congrArg ((∫ ab, lines ab ∂pairLaw k b) + ·)
          (integral_indicator_const ((n:ℝ)^2) E.to_countable.measurableSet)

theorem cost_bound (A : Matrix n) (s : ℝ) {k : ℕ} (hk : 0 < k) (st : DenseOuter.State n)
    (u : unitInterval) : cost A s hk st u ≤ 2*(n:ℝ)*k + (if bad A s hk st u then (n:ℝ)^2 else 0) := by
  cases st with
  | none =>
    simp [cost, checkTrace_entries, bad]
    positivity
  | some b =>
    let ab := sample k (some b) u
    have h : ((checkBatch ab.1 ab.2).card:ℝ) ≤ 2*(n:ℝ)*k := by
      have hn := checkBatch_card ab.1 ab.2
      simp only [Fintype.card_fin] at hn
      have hr : ((checkBatch ab.1 ab.2).card:ℝ) ≤ (k:ℝ)*n+n*k := by exact_mod_cast hn
      linarith
    change (((checkTrace A s (some b) hk ab.1 ab.2).map Finset.card).sum : ℝ) ≤
      2*(n:ℝ)*k + (if s < fullGap A (empiricalMix hk ab.1) (empiricalMix hk ab.2) then (n:ℝ)^2 else 0)
    rw [checkTrace_entries]
    by_cases hb : s < fullGap A (empiricalMix hk ab.1) (empiricalMix hk ab.2) <;> simp [hb,h]

#print axioms sample_law
#print axioms reject_law
#print axioms expected_cost
end
end Paper01.Upper.ZeroPublicSampler
