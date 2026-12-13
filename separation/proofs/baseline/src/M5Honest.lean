import M5FirstStop
namespace Review.Manuscript
open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch
open BinaryReduction.WholeWindow MeasureTheory Bandit Filter Real Complexity
open scoped Classical
noncomputable section
variable {n : ℕ} {D : InputClass} {s Q : ℝ} {t : BinaryReduction.WholeWindow.Task}
variable {Ω : Type}


def named [MeasurableSpace Ω] : (t : BinaryReduction.WholeWindow.Task) → (Ω → Output t n) → Prop
  | .value, f => Measurable (β:=ℝ) (fun w => (f w:ℝ))
  | .gap, f => ∀ i, Measurable (fun w => (upperModelStrategy (f w).1).val i) ∧
      Measurable (fun w => (upperModelStrategy (f w).2).val i)
  | .both, f => Measurable (fun w => (f w).1) ∧ ∀ i,
      Measurable (fun w => (upperModelStrategy (f w).2.1).val i) ∧
      Measurable (fun w => (upperModelStrategy (f w).2.2).val i)

def terminates : Complexity.Family := fun n D t s Q =>
  ∃ _ : NeZero n, ∃ (Ω : Type) (m : MeasurableSpace Ω), letI := m
  ∃ (μ : Measure Ω), IsProbabilityMeasure μ ∧
  ∃ (ask : Ω → Rule (Cell n) ℚ) (stop : Ω → Test n) (out : Ω → History n → Output t n),
  (∀ j r (p : List (Cell n) → Prop), MeasurableSet {w | p (ask w j r)}) ∧
  (∀ r, MeasurableSet {w | stop w r = true}) ∧
  (∀ r, named t (fun w => out w r)) ∧
  ∃ time : MatrixInput n → Ω → ℕ, ∀ A, Allowed D A →
    let tr := fun w => observe ask (time A w) A w
    let c := fun w => ((addresses (tr w)).card:ℝ)
    let success := {w | Good A s t (out w (tr w))}
    (∀ w, (∀ j<time A w, stop w (observe ask j A w)=false) ∧ stop w (tr w)=true) ∧
    Measurable (time A) ∧ Measurable c ∧ Integrable c μ ∧ (∫ w, c w ∂μ) ≤ Q ∧
    MeasurableSet success ∧ 2/3 ≤ μ.real success

variable [NeZero n]
theorem toStable (h : terminates n D t s Q) : Complexity.Admissible n D t s Q := by
  obtain ⟨_,Ω,m,μ,pr,ask,z,out,_,_,_,d,ok⟩ := h
  let l := fun A w => observe ask (d A w) A w
  refine ⟨Ω,m,μ,pr,Or.inl ⟨freeze ask z,fun w r => out w (cut (z w) r),
    fun A w => out w (l A w),fun A w => (addresses (l A w)).card,?_⟩⟩
  intro A ha
  obtain ⟨stop,_,_,cost⟩ := ok A ha
  refine ⟨fun w => ⟨d A w,fun k hk => ?_⟩,cost⟩
  have b := stopped _ (stop w).1 (stop w).2 k hk
  exact ⟨congrArg (out w) b.1,congrArg Finset.card b.2⟩

theorem ofFixed {R : ℕ} (h : Limited n D t s R Q) : terminates n D t s Q := by
  obtain ⟨Ω,fi,m,μ,prob,sg,ask,out,ok⟩ := h
  let := m
  let := fi
  let := prob
  let := sg
  refine ⟨inferInstance,Ω,m,μ,prob,ask,fun _ r => decide (R ≤ r.length),out,
    fun _ _ _ => (Set.toFinite _).measurableSet,fun _ => (Set.toFinite _).measurableSet,
    ?_,fun _ _ => R,?_⟩
  · intro r
    cases t <;> unfold named
    · exact measurable_of_finite _
    · exact fun _ => ⟨measurable_of_finite _,measurable_of_finite _⟩
    · exact ⟨measurable_of_finite _,fun _ => ⟨measurable_of_finite _,measurable_of_finite _⟩⟩
  intro A ha
  let c := fun w => ((addresses (observe ask R A w)).card:ℝ)
  have bnd (w : Ω) : c w ≤ Q := by unfold c;rw [((ok A ha).1 w).1];exact ((ok A ha).1 w).2
  have hi : Integrable c μ := Integrable.of_bound (measurable_of_finite _).aestronglyMeasurable Q
    (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ c w by unfold c;positivity)]
      exact bnd w)
  refine ⟨fun w => ?_,measurable_of_finite _,measurable_of_finite _,hi,?_,
    (Set.toFinite _).measurableSet,(ok A ha).2⟩
  · simp [len]
  exact (integral_mono hi (integrable_const Q) bnd).trans_eq (by simp)

theorem sandwich : Between terminates := by
  intro n nz D t s q
  exact ⟨fun ⟨_,alg⟩ => ofFixed alg, toStable⟩

#print axioms sandwich
end
end Review.Manuscript

