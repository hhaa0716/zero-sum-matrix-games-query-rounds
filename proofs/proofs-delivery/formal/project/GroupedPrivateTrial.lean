import GroupedPrivateAtom
import GroupedStageLaw
import UniformTreePath

/-! A grouped stage of §5 runs on the same input-independent distribution
of private seeds for every payoff matrix. A single seed first selects all
group survey sets; the cover and empirical indices are then drawn only
after the preceding line observations used by their actual LP laws. -/
namespace Paper01.Upper.GroupedPrivateTrial
open MeasureTheory DenseStage
open scoped Classical
noncomputable section
variable {n N k : ℕ} [NeZero n]

def sample (A : Matrix n) (T H R : ℕ) (v δ : ℝ) (L : ℕ)
    (t : ℕ) (st : GroupedPrefix.State n N k) (z : GroupedPrivateAtom.Seeds) :
    GroupedKernel.Outcome n H N k :=
  GroupedPrivateAtom.draw A (GroupedTransition.groupMap A T H v δ L st t) R
    (GroupedTransition.rowsAfter A T H R v δ L st t) v δ L z

abbrev Seeds (T : ℕ) := Fin T → GroupedPrivateAtom.Seeds
def law (T : ℕ) : Measure (Seeds T) := Measure.pi (fun _ : Fin T => GroupedPrivateAtom.seedLaw)
instance (T : ℕ) : IsProbabilityMeasure (law T) := by unfold law; infer_instance

def path (A : Matrix n) (T H R : ℕ) (v δ : ℝ) (L : ℕ)
    (st : GroupedPrefix.State n N k) (z : Seeds T) : GroupedStageLaw.Choices n T H N k :=
  UniformTreePath.path (sample A T H R v δ L)
    (fun t st => GroupedTransition.advance A T H R v δ L st t) T 0 st z

theorem path_atom (A : Matrix n) (T H R : ℕ) (v δ η : ℝ) (L m : ℕ)
    (st : GroupedPrefix.State n N k) (w : GroupedStageLaw.Choices n T H N k) :
    MeasurableSet {z | path A T H R v δ L st z = w} ∧
      (law T).real {z | path A T H R v δ L st z = w} =
        GroupedStageLaw.pathMass A v δ η L m T H R st w := by
  apply UniformTreePath.path_law GroupedPrivateAtom.seedLaw
    (fun t st => GroupedTransition.kernel A T H R v δ L m st t)
    (sample A T H R v δ L) (fun t st => GroupedTransition.advance A T H R v δ L st t)
  · intro t s a
    exact GroupedPrivateAtom.fiber_meas A _ R _ v δ L a
  · intro t s a
    exact GroupedPrivateAtom.atom_law A _ R _ s.tape v δ L m t a

private theorem compact_interval_standard : StandardBorelSpace unitInterval := by
  let _ : PolishSpace unitInterval := (isClosed_Icc : IsClosed (Set.Icc (0:ℝ) 1)).polishSpace
  infer_instance

attribute [local instance] compact_interval_standard
/-- This conversion uses only the number of iterations, independent of the
matrix, threshold, LP optima, and all answers. -/
def expand (T : ℕ) : unitInterval → Seeds T :=
  (Measure.exists_measurable_map_eq (law T)).choose

def stage (A : Matrix n) (T H R : ℕ) (v δ : ℝ) (L : ℕ)
    (st : GroupedPrefix.State n N k) (u : unitInterval) : GroupedStageLaw.Choices n T H N k :=
  path A T H R v δ L st (expand T u)

theorem stage_atom (A : Matrix n) (T H R : ℕ) (v δ η : ℝ) (L m : ℕ)
    (st : GroupedPrefix.State n N k) (w : GroupedStageLaw.Choices n T H N k) :
    MeasurableSet {u | stage A T H R v δ L st u = w} ∧
      (volume : Measure unitInterval).real {u | stage A T H R v δ L st u = w} =
        GroupedStageLaw.pathMass A v δ η L m T H R st w := by
  have h := path_atom A T H R v δ η L m st w
  have spec := (Measure.exists_measurable_map_eq (law T)).choose_spec
  have me : Measurable (expand T) := spec.1
  have prob : (volume : Measure unitInterval).map (expand T) = law T := spec.2
  refine ⟨me h.1, ?_⟩
  have eq := h.2
  rw [←prob, Measure.real, Measure.map_apply me h.1] at eq
  exact eq

#print axioms stage_atom
end
end Paper01.Upper.GroupedPrivateTrial
