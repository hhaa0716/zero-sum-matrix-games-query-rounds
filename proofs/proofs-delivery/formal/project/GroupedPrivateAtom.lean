import GroupedKernel
import UniformTriple

/-! Four independent, input-independent unit-uniform seeds implement one
physical grouped round. Only the first seed and the current row groups choose
the survey. The covered columns then use the resulting observed rows, and
only those covered columns and rows determine the two last sampling laws. -/

namespace Paper01.Upper.GroupedPrivateAtom
open DenseStage DensePrefix MeasureTheory Finset
open scoped Classical
noncomputable section

abbrev Seeds := unitInterval × UniformTriple.Seeds
def seedLaw : Measure Seeds := (volume : Measure unitInterval).prod UniformTriple.seedLaw
instance : IsProbabilityMeasure seedLaw := by unfold seedLaw; infer_instance

variable {n H N k : ℕ} [NeZero n]

omit [NeZero n] in
/-- Sample the row addresses without using a matrix or evaluated rows. The
fixed finite law is precisely the pushforward of the H independent within-group
surveys. Its input is only their physical groups and the query allowance. -/
private theorem survey_exists (G : Fin H → Finset (Fin n)) (R : ℕ) :
    ∃ f : unitInterval → GroupedSurveyCode.Tag n H, ∀ q,
      MeasurableSet {u | f u = q} ∧
      (volume : Measure unitInterval).real {u | f u = q} = GroupedSurveyCode.prob G R q := by
  let S := GroupedSurveyCode.Tag n H
  let : MeasurableSpace S := ⊤
  have : DiscreteMeasurableSpace S := ⟨fun _ => trivial⟩
  let p : stdSimplex ℝ S := ⟨GroupedSurveyCode.prob G R, GroupedSurveyCode.prob_nonneg G R,
    GroupedSurveyCode.prob_total G R⟩
  let P : Measure S := (UniformBlocks.weightPMF p).toMeasure
  have : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (UniformBlocks.weightPMF p).toMeasure)
  obtain ⟨f,hm,hf⟩ := Measure.exists_measurable_map_eq P
  refine ⟨f,fun q => ⟨hm (measurableSet_singleton q), ?_⟩⟩
  change (volume : Measure unitInterval).real (f ⁻¹' {q}) = p.val q
  rw [Measure.real, ← Measure.map_apply hm (measurableSet_singleton q), hf]
  change ((UniformBlocks.weightPMF p).toMeasure {q}).toReal = p.val q
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact ENNReal.toReal_ofReal (p.property.1 q)

def survey (G : Fin H → Finset (Fin n)) (R : ℕ) : unitInterval → GroupedSurveyCode.Tag n H :=
  (survey_exists G R).choose

omit [NeZero n] in
theorem survey_spec (G : Fin H → Finset (Fin n)) (R : ℕ) (q : GroupedSurveyCode.Tag n H) :
    MeasurableSet {u | survey G R u = q} ∧
      (volume : Measure unitInterval).real {u | survey G R u = q} = GroupedSurveyCode.prob G R q :=
  (survey_exists G R).choose_spec q

def afterSurvey (A : Matrix n) (B : Set (Fin n)) (v δ : ℝ) (L : ℕ)
    (u : UniformTriple.Seeds) : Atom n N k :=
  UniformTriple.sample (DenseStateKernel.firstLaw A B v L)
    (DenseStateKernel.rows A B v δ) (DenseStateKernel.cols A B v δ) u

def draw (A : Matrix n) (G : Fin H → Finset (Fin n)) (R : ℕ)
    (B : GroupedSurveyCode.Tag n H → Set (Fin n)) (v δ : ℝ) (L : ℕ)
    (u : Seeds) : GroupedKernel.Outcome n H N k :=
  let q := survey G R u.1
  (q, afterSurvey A (B q) v δ L u.2)

theorem fiber (A : Matrix n) (G : Fin H → Finset (Fin n)) (R : ℕ)
    (B : GroupedSurveyCode.Tag n H → Set (Fin n)) (v δ : ℝ) (L : ℕ)
    (w : GroupedKernel.Outcome n H N k) :
    {u | draw A G R B v δ L u = w} =
      {s | survey G R s = w.1} ×ˢ {s | afterSurvey A (B w.1) v δ L s = w.2} := by
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_prod, draw, Prod.ext_iff]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨h, by simpa only [h] using h'⟩
  · rintro ⟨h, h'⟩
    exact ⟨h, by simpa only [h] using h'⟩

theorem fiber_meas (A : Matrix n) (G : Fin H → Finset (Fin n)) (R : ℕ)
    (B : GroupedSurveyCode.Tag n H → Set (Fin n)) (v δ : ℝ) (L : ℕ)
    (w : GroupedKernel.Outcome n H N k) :
    MeasurableSet {u | draw A G R B v δ L u = w} := by
  rw [fiber]
  apply (survey_spec G R w.1).1.prod
  exact UniformTriple.measurable_sample _ _ _ (measurableSet_singleton w.2)

theorem atom_law (A : Matrix n) (G : Fin H → Finset (Fin n)) (R : ℕ)
    (B : GroupedSurveyCode.Tag n H → Set (Fin n)) (tape : Tape n N k)
    (v δ : ℝ) (L m t : ℕ) (w : GroupedKernel.Outcome n H N k) :
    seedLaw.real {u | draw A G R B v δ L u = w} = GroupedKernel.mass A G R B tape v δ L m t w := by
  rw [fiber, seedLaw, measureReal_prod_prod, (survey_spec G R w.1).2]
  exact congrArg (GroupedSurveyCode.prob G R w.1 * ·)
    (UniformTriple.atom_law (DenseStateKernel.firstLaw A (B w.1) v L)
      (DenseStateKernel.rows A (B w.1) v δ) (DenseStateKernel.cols A (B w.1) v δ) w.2)

/-- For a fixed seed only the queried group branch and the actual freshly
sampled columns can affect the result. The two post-survey row-set functions
need agree only at the single realised survey tag. -/
theorem draw_observed (A A' : Matrix n) (G : Fin H → Finset (Fin n)) (R : ℕ)
    (B B' : GroupedSurveyCode.Tag n H → Set (Fin n)) (v δ : ℝ) (L : ℕ) (u : Seeds)
    (same : B (survey G R u.1) = B' (survey G R u.1))
    (agree : ∀ i j, i ∈ B (survey G R u.1) ∨
      j ∈ Set.range (UniformBlocks.drawBlock N
        (DenseStateKernel.firstLaw A (B (survey G R u.1)) v L) u.2.1) → A i j = A' i j) :
    draw (N:=N) (k:=k) A G R B v δ L u = draw A' G R B' v δ L u := by
  let q := survey G R u.1
  have old := DenseStateKernel.firstLaw_agrees A A' (B q) v L
    (fun i hi => funext fun j => agree i j (Or.inl hi))
  have opt : DenseStateKernel.solver A (B q) v δ
        (UniformBlocks.drawBlock N (DenseStateKernel.firstLaw A (B q) v L) u.2.1) =
      DenseStateKernel.solver A' (B q) v δ
        (UniformBlocks.drawBlock N (DenseStateKernel.firstLaw A (B q) v L) u.2.1) :=
    DenseStateKernel.solver_agrees A A' (B q) v δ _ agree
  change (q, afterSurvey (N:=N) (k:=k) A (B q) v δ L u.2) =
      (q, afterSurvey A' (B' q) v δ L u.2)
  rw [← (show B q = B' q from same)]
  simp only [afterSurvey, UniformTriple.sample, ← old, DenseStateKernel.rows,
    DenseStateKernel.cols, opt]

#print axioms atom_law
#print axioms draw_observed
end
end Paper01.Upper.GroupedPrivateAtom



