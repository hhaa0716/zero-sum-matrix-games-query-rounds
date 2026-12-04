import DenseStageLaw
import UniformTriple
import UniformTree

/-! The finite tree in DenseStageLaw equals execution using a fixed private
probability space shared by every input matrix. Each step draws the first
column tuple, then uses just the LP of the observed rows and those freshly
drawn columns to sample its dual rows and its estimated columns. -/

namespace Paper01.Upper.DenseUniformLaw

open MeasureTheory DenseStage DensePrefix
noncomputable section
variable {n N k : ℕ} [NeZero n]

def draw (A : Matrix n) (B : Set (Fin n)) (v δ : ℝ) (L : ℕ)
    (u : UniformTriple.Seeds) : Atom n N k :=
  UniformTriple.sample (DenseStateKernel.firstLaw A B v L)
    (DenseStateKernel.rows A B v δ) (DenseStateKernel.cols A B v δ) u

theorem measurable_draw (A : Matrix n) (B : Set (Fin n)) (v δ : ℝ) (L : ℕ) :
    Measurable (draw (N := N) (k := k) A B v δ L) :=
  UniformTriple.measurable_sample _ _ _

theorem draw_atom (A : Matrix n) (B : Set (Fin n)) (tape : Tape n N k)
    (v δ : ℝ) (L m t : ℕ) (a : Atom n N k) :
    UniformTriple.seedLaw.real {u | draw A B v δ L u = a} =
      DenseStateKernel.weight A B tape v δ L m t a :=
  UniformTriple.atom_law _ _ _ a

/-- On the same random tape the two matrices give the same sampled
indices if they agree on the old rows and the columns that were actually
selected by the first draw. This condition concerns one observed branch. -/
theorem draw_observed (A A' : Matrix n) (B : Set (Fin n)) (v δ : ℝ) (L : ℕ)
    (u : UniformTriple.Seeds)
    (agree : ∀ i j, i ∈ B ∨ j ∈ Set.range
      (UniformBlocks.drawBlock N (DenseStateKernel.firstLaw A B v L) u.1) → A i j = A' i j) :
    draw (N := N) (k := k) A B v δ L u = draw A' B v δ L u := by
  have old := DenseStateKernel.firstLaw_agrees A A' B v L
    (fun i hi => funext (fun j => agree i j (Or.inl hi)))
  have opt := DenseStateKernel.solver_agrees A A' B v δ _ agree
  simp only [draw, UniformTriple.sample, ← old, DenseStateKernel.rows, DenseStateKernel.cols, opt]

def call (A : Matrix n) (initial : Set (Fin n)) (v δ : ℝ) (L : ℕ)
    (t : ℕ) (tape : Tape n N k) (u : UniformTriple.Seeds) : Atom n N k :=
  draw A (branchRows A initial tape v δ L t) v δ L u

/-- In particular, any estimate in DenseStageLaw for a terminal failure
event is a bound on a genuinely measurable event in this single external
private tape. Arbitrary terminal predicates are allowed for a fixed input,
as only finitely many action sequences can be reached. -/
theorem private_tape_chance (A : Matrix n) (initial : Set (Fin n)) (v δ : ℝ)
    (L m T : ℕ) (event : Tape n N k → Prop) (base : Tape n N k) :
    let output := UniformTree.run (call A initial v δ L) write T 0 base
    MeasurableSet {ω | event (output ω)} ∧
      (Measure.pi (fun _ : Fin T => UniformTriple.seedLaw)).real {ω | event (output ω)}
        = DenseStageLaw.chance A initial v δ L m T event base := by
  apply UniformTree.event_law UniformTriple.seedLaw (DenseStageLaw.kernel A initial v δ L m)
    (call A initial v δ L) write event
  · intro t tape a
    exact measurable_draw A (branchRows A initial tape v δ L t) v δ L (measurableSet_singleton a)
  · intro t tape a
    exact draw_atom A (branchRows A initial tape v δ L t) tape v δ L m t a

#print axioms private_tape_chance

theorem private_tape_prefix_bound (A : Matrix n) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (initial : Set (Fin n)) (v δ ξ : ℝ) (L m T : ℕ) (hδ : 0 < δ) (hξ : 0 < ξ)
    (hξ1 : ξ < 1)
    (hN : N = Paper01.DrawCounts.columnDraws n (Paper01.DrawCounts.netSize n δ) ((2:ℝ)^m) δ ξ)
    (budget : Real.log (2*(n:ℝ)/ξ) ≤ 2*((k+1:ℕ):ℝ)*δ^2) (base : Tape n N k) :
    (Measure.pi (fun _ : Fin T => UniformTriple.seedLaw)).real
      {ω | ¬ validPrefix A initial (UniformTree.run (call A initial v δ L) write T 0 base ω)
        v δ L m T} ≤ (T:ℝ)*(3*ξ) := by
  let event := fun tape : Tape n N k => ¬validPrefix A initial tape v δ L m T
  exact (private_tape_chance A initial v δ L m T event base).2.le.trans
    (DenseStageLaw.trial_event_draws A hA initial v δ ξ L m T hδ hξ hξ1 hN budget event base
      (fun _ ok er => er ok))

#print axioms draw_observed
#print axioms private_tape_prefix_bound

instance unitInterval_standard : StandardBorelSpace unitInterval := by
  let _ : PolishSpace unitInterval := (isClosed_Icc : IsClosed (Set.Icc (0:ℝ) 1)).polishSpace
  infer_instance

/-- Repackage a stage of deterministic length in one outer uniform seed.
The conversion depends only on the length, never on the input or answers. -/
def expand (T : ℕ) : unitInterval → Fin T → UniformTriple.Seeds :=
  (Measure.exists_measurable_map_eq (Measure.pi (fun _ : Fin T => UniformTriple.seedLaw))).choose

theorem uniform_outer_seed_chance (A : Matrix n) (initial : Set (Fin n)) (v δ : ℝ)
    (L m T : ℕ) (event : Tape n N k → Prop) (base : Tape n N k) :
    let output := UniformTree.run (call A initial v δ L) write T 0 base
    MeasurableSet {u | event (output (expand T u))} ∧
      (volume : Measure unitInterval).real {u | event (output (expand T u))}
        = DenseStageLaw.chance A initial v δ L m T event base := by
  obtain ⟨hm, he⟩ := private_tape_chance A initial v δ L m T event base
  have spec := (Measure.exists_measurable_map_eq
    (Measure.pi (fun _ : Fin T => UniformTriple.seedLaw))).choose_spec
  have m : Measurable (expand T) := spec.1
  have law : (volume : Measure unitInterval).map (expand T) =
    Measure.pi (fun _ : Fin T => UniformTriple.seedLaw) := spec.2
  refine ⟨m hm, ?_⟩
  rw [← law, Measure.real, Measure.map_apply m hm] at he
  exact he

#print axioms uniform_outer_seed_chance

end
end Paper01.Upper.DenseUniformLaw
