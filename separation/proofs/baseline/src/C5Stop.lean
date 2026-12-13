import T4Upper
import V2Theorem
import E3Full

namespace Complexity
open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch
open BinaryReduction.WholeWindow MeasureTheory Bandit Filter Real RangeProof
noncomputable section
universe u
variable {n : ℕ} [NeZero n] {D : InputClass} {s Q : ℝ} {t : BinaryReduction.WholeWindow.Task}

/-- The terminal answer and cost must stabilize on every permitted input and
every tape. Dependence of the stopping time on both is allowed. -/
def Stable {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (n : ℕ) [NeZero n]
    (D : InputClass) (t : BinaryReduction.WholeWindow.Task) (s Q : ℝ) : Prop :=
  ∃ (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → Output t n)
    (Y : MatrixInput n → Ω → Output t n) (C : MatrixInput n → Ω → ℕ),
    ∀ A : MatrixInput n, Allowed D A →
      (∀ w, ∃ h, ∀ k, h ≤ k → out w (observe ask k A w) = Y A w ∧
        (addresses (observe ask k A w)).card = C A w) ∧
      Integrable (fun w => (C A w:ℝ)) μ ∧ (∫ w, (C A w:ℝ) ∂μ) ≤ Q ∧
      MeasurableSet {w | Good A s t (Y A w)} ∧ 2/3 ≤ μ.real {w | Good A s t (Y A w)}

def Admissible (n : ℕ) [NeZero n] (D : InputClass) (t : BinaryReduction.WholeWindow.Task)
    (s Q : ℝ) : Prop :=
  ∃ (Ω : Type) (m : MeasurableSpace Ω), letI := m
    ∃ (μ : Measure Ω), IsProbabilityMeasure μ ∧
      (Stable μ n D t s Q ∨ ∃ R, FirstReadAlgorithm (n:=n) μ D t s R Q)

theorem allow {R : ℕ} (h : Limited n D t s R Q) : Admissible n D t s Q := by
  obtain ⟨Ω,m,μ,p,a⟩ := h.model
  exact ⟨Ω,m,μ,p,Or.inr ⟨R,a⟩⟩

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

theorem asValue (h : Stable μ n D .value s Q) : Matched.Halting n μ s Q := by
  obtain ⟨ask,out,Y,C,ok⟩ := h
  have q (A : Matched.Board n) := ok (Matched.matrix A) (binary_allowed D (Matched.binary A))
  refine ⟨ask,out,fun w A => Y (Matched.matrix A) w,fun w A => C (Matched.matrix A) w,
    fun w A => (q A).1 w,?_⟩
  intro A
  have e : {w | Good (Matched.matrix A) s .value (Y (Matched.matrix A) w)} =
      {w | |(show ℝ from Y (Matched.matrix A) w) - Matched.value A| ≤ s/2} := by
    unfold Good Paper01.NearModel.Good
    rw [Matched.sameTable];rfl
  exact ⟨(q A).2.1,(q A).2.2.1,e ▸ (q A).2.2.2⟩

theorem asColumn (h : Stable μ n D t s Q) (ht : t = .gap ∨ t = .both) :
    HaltingColumn n μ s Q := by
  obtain ⟨ask,out,Y,C,ok⟩ := h
  have projection : ∃ y : Output t n → Mix (Fin n),
      ∀ (A : MatrixInput n) (z : Output t n), Good A s t z → Edge2.Secure s A (y z) := by
    rcases ht with rfl|rfl
    · exact ⟨fun z => upperModelStrategy z.2,fun A z h =>
        Edge2.gapSecure A (upperModelStrategy z.1) _ h⟩
    · exact ⟨fun z => upperModelStrategy z.2.2,fun A z h =>
        Edge2.gapSecure A (upperModelStrategy z.2.1) _ h.2⟩
  obtain ⟨y,correct⟩ := projection
  refine ⟨ask,fun w h => y (out w h),fun A w => y (Y A w),fun A w => (C A w:ℝ),
    fun A => {w | Good A s t (Y A w)},?_⟩
  intro A hA
  obtain ⟨stop,hi,c,hm,p⟩ := ok A (binary_allowed D hA)
  refine ⟨?_,hm,p,fun w hw => correct A _ hw,hi,c⟩
  intro w
  obtain ⟨r,hr⟩ := stop w
  exact ⟨r,fun k hk => ⟨congrArg y (hr k hk).1,congrArg Nat.cast (hr k hk).2⟩⟩

theorem toValue (h : Admissible n D .value s Q) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω), letI := m
      ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧ Matched.Estimator n μ s Q := by
  obtain ⟨W,m,ν,p,h⟩ := h
  refine ⟨W,m,ν,p,?_⟩
  rcases h with a|⟨R,a⟩
  · exact Matched.halting (asValue a)
  · exact Matched.fromPaper a

theorem toColumn (h : Admissible n D t s Q) (ht : t = .gap ∨ t = .both) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω), letI := m
      ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧
        (HaltingColumn n μ s Q ∨ Finds n μ s Q) := by
  obtain ⟨W,m,ν,p,h⟩ := h
  refine ⟨W,m,ν,p,?_⟩
  rcases h with a|⟨R,a⟩
  · exact Or.inl (asColumn a ht)
  · right
    rcases ht with rfl|rfl
    · exact pair (Or.inl a)
    · exact pair (Or.inr a)

#print axioms allow
#print axioms asValue
#print axioms asColumn
#print axioms toValue
#print axioms toColumn
end
end Complexity

