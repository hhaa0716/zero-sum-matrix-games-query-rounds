import DrawApplications
import UniformTriple
import VaryingSeed
import ZeroErrorSampling

/-! Adaptive finite sampling from one input-independent product of uniform seeds.
    Sample counts are chosen in advance; the simplex at a draw can depend on the
    entire preceding state. No measurable structure is required on that state. -/
namespace Paper01.FrontStageRandom

open Finset MeasureTheory SamplingHit ColumnSampling Upper
open Upper.IntervalSolver UniformBlocks
open scoped Classical
noncomputable section

abbrev Tape (T : ℕ) := Fin T → unitInterval

def law (T : ℕ) : Measure (Tape T) :=
  Measure.pi (fun _ : Fin T => (volume : Measure unitInterval))

instance (T : ℕ) : IsProbabilityMeasure (law T) := by unfold law; infer_instance

variable {n : ℕ} [NeZero n]

/-- The transfer statement is about all vectors dominated by the sampled
    reference distribution, even ones selected after reading the sample. -/
theorem cover_failure (A : Fin n → Fin n → ℝ) (unit : ∀ i j, A i j ∈ Set.Icc 0 1)
    (p : Mix (Fin n)) {D δ ξ : ℝ} (hD : 0<D) (hδ : 0<δ) (hξ : 0<ξ) (hξ' : ξ<1) :
    failureMass (DrawCounts.columnDraws n (DrawCounts.netSize n δ) D δ ξ) p.val
      (fun w => DenseTransfer.ColumnCover A (Set.range w) (fun j => D*p.val j) δ) ≤ ξ := by
  simpa only [← covers_iff_transfer] using
    DrawApplications.columns A unit p.val p.property.1 p.property.2 hD hδ hξ hξ'

def EmpiricalAccurate (A : Fin n → Fin n → ℝ) (p : Mix (Fin n)) (δ : ℝ)
    {m : ℕ} (w : Fin m → Fin n) : Prop :=
  ∀ i, |SamplingNet.empirical (A i) w - mean p (A i)| < δ

theorem empirical_failure (A : Fin n → Fin n → ℝ) (unit : ∀ i j, A i j ∈ Set.Icc 0 1)
    (p : Mix (Fin n)) {δ ξ : ℝ} (hδ : 0<δ) (hξ : 0<ξ) (hξ' : ξ<1) :
    failureMass (DrawCounts.empiricalDraws n δ ξ) p.val (EmpiricalAccurate A p δ) ≤ ξ := by
  simpa only [failureMass, EmpiricalAccurate, not_forall, not_lt, mean] using
    DrawApplications.empirical_payoffs p.val p.property.1 p.property.2 A unit hδ hξ hξ'

omit [NeZero n] in
theorem empirical_mean_bound (A : Fin n → Fin n → ℝ) (p : Mix (Fin n)) {δ : ℝ}
    {m : ℕ} (hm : 0<m) (w : Fin m → Fin n) (h : EmpiricalAccurate A p δ w) (i : Fin n) :
    |mean (ZeroError.empiricalMix hm w) (A i) - mean p (A i)| ≤ δ := by
  rw [ZeroError.empirical_mean]
  exact (h i).le

variable {X : Type*}

def sample (d : ℕ → ℕ) (p : ℕ → X → Mix (Fin n)) (t : ℕ) (x : X) :
    unitInterval → Fin (d t) → Fin n := drawBlock (d t) (p t x)

/-- All terminal events are measurable for a fixed input. A history-dependent
    choice of a distribution from an uncountable simplex is harmless, because
    the branching alphabet at each draw is finite. -/
theorem event_measurable (d : ℕ → ℕ) (p : ℕ → X → Mix (Fin n))
    (step : (t : ℕ) → X → (Fin (d t) → Fin n) → X)
    (event : X → Prop) (T t : ℕ) (x : X) :
    MeasurableSet {z | event (VaryingSeed.run (sample d p) step T t x z)} :=
  (VaryingSeed.event_law (volume : Measure unitInterval) (fun j y w => drawWeight (p j y).val w)
    (sample d p) step event
    (fun j y w => (drawBlock_spec (d j) (p j y)).1 (measurableSet_singleton w))
    (fun j y w => UniformTriple.block_atom (p j y) w) T t x).1

/-- Allocate one conditional failure budget to each call, even if later calls
    use the sampled active rows, columns, or local strategies of earlier calls.
    Consecutive calls that use only the same previously read answers need no
    additional entry-query batch. -/
theorem success (d : ℕ → ℕ) (p : ℕ → X → Mix (Fin n))
    (step : (t : ℕ) → X → (Fin (d t) → Fin n) → X)
    (ok : (t : ℕ) → X → (Fin (d t) → Fin n) → Prop) (invariant : ℕ → X → Prop)
    (win : X → Prop) (T : ℕ) (ξ : ℕ → ℝ) (hξ : ∀ t<T, 0≤ξ t)
    (failure : ∀ t<T, ∀ x, invariant t x → failureMass (d t) (p t x).val (ok t x) ≤ ξ t)
    (advance : ∀ t<T, ∀ x, invariant t x → ∀ w, ok t x w → invariant (t+1) (step t x w))
    (fin : ∀ x, invariant T x → win x) (x₀ : X) (start : invariant 0 x₀) :
    1 - ∑ t ∈ range T, ξ t ≤ (law T).real {z | win (VaryingSeed.run (sample d p) step T 0 x₀ z)} := by
  classical
  let weight := fun (t : ℕ) (x : X) (w : Fin (d t) → Fin n) => drawWeight (p t x).val w
  let bad := fun z => ¬win (VaryingSeed.run (sample d p) step T 0 x₀ z)
  have e := VaryingSeed.event_law (volume : Measure unitInterval) weight (sample d p) step
    (fun x => ¬win x) (fun j y w => (drawBlock_spec (d j) (p j y)).1 (measurableSet_singleton w))
    (fun j y w => UniformTriple.block_atom (p j y) w) T 0 x₀
  have h : (law T).real {z | bad z} ≤ ∑ t ∈ range T, ξ t := by
    apply e.2.le.trans
    apply VaryingTree.first_failure weight step
      (fun j x w => prod_nonneg fun i _ => (p j x).property.1 (w i))
      (fun j x => drawWeight_total _ (p j x).property.2 _) invariant _ T ξ hξ
    · intro t ht x hx
      apply le_trans _ (failure t ht x hx)
      apply sum_le_sum_of_subset_of_nonneg
      · intro w hw
        simp only [mem_filter, mem_univ, true_and] at hw ⊢
        exact fun hok => hw (advance t ht x hx w hok)
      · exact fun w _ _ => prod_nonneg fun i _ => (p t x).property.1 (w i)
    · exact fun x hx => not_not_intro (fin x hx)
    · exact start
  have eq : {z | win (VaryingSeed.run (sample d p) step T 0 x₀ z)} = {z | bad z}ᶜ := by
    ext z
    simp [bad]
  rw [eq, measureReal_compl e.1, probReal_univ]
  linarith

end
end Paper01.FrontStageRandom
