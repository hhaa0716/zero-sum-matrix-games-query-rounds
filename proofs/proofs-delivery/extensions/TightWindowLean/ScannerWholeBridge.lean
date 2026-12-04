import TightBudgetModel
import SingleLog.ScannerMain
import SingleLog.BatchPadding

/-! One transcript-only rule on bounded rational matrices, expressed in the
private-coin model used to define the six optimal batch counts. -/
namespace BinaryReduction.ScannerWholeBridge

open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel
open Paper01.Upper Paper01.SingleLog MeasureTheory
open scoped Classical
noncomputable section

private def table {n : ℕ} (A : MatrixInput n) : RectangleRun.Table n := fun c => A c.1 c.2

def project {n : ℕ} (p : ExactBranch.Report n) :
    (t : WholeWindow.Task) → WholeWindow.Output t n
  | .value => p.1
  | .gap => (OutputMatch.lowerModelStrategy p.2.1, OutputMatch.lowerModelStrategy p.2.2)
  | .both => (p.1, OutputMatch.lowerModelStrategy p.2.1, OutputMatch.lowerModelStrategy p.2.2)

private theorem projected_good {n : ℕ} [NeZero n] (A : MatrixInput n) (s : ℝ)
    (p : ExactBranch.Report n) (t : WholeWindow.Task) (h : ExactBranch.jointGood (table A) s p) :
    WholeWindow.Good A s t (project p t) := by
  cases t with
  | value => exact h.1
  | gap => exact h.2
  | both => exact h

/-- The same finite tape, query rule and report apply to all inputs. The
joint win probability is measured before projecting to either marginal. -/
theorem at_dimension {n : ℕ} [NeZero n] {s q : ℝ} {B : ℕ}
    (h : ScannerMain.HasJointAlgorithm n s B q) :
    ∃ (Ω : Type) (fin : Fintype Ω) (inh : Nonempty Ω),
      letI : MeasurableSpace Ω := ⊤
      let μ := (@PMF.uniformOfFintype Ω fin inh).toMeasure
      ∃ (ask : Ω → Rule (Cell n) ℚ)
        (report : Ω → Transcript (Cell n) ℚ → ExactBranch.Report n),
        ∀ (D : WholeWindow.InputClass) (A : MatrixInput n), WholeWindow.Allowed D A →
          (∀ w, queryCount (observe ask B A w) ≤ n*n ∧ (queryCount (observe ask B A w) : ℝ) ≤ q) ∧
          ∀ t : WholeWindow.Task, SparseMatching.Performance μ ask B A q
            {w | WholeWindow.Good A s t (project (report w (observe ask B A w)) t)} := by
  obtain ⟨Ω,fin,inh,b,ask,decode,hb,cert⟩ := h
  let : Fintype Ω := fin
  let : Nonempty Ω := inh
  let : MeasurableSpace Ω := ⊤
  let : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  let μ := (PMF.uniformOfFintype Ω).toMeasure
  let padded (w : Ω) := BatchPadding.pad (ask w) b
  let report (w : Ω) (tr : Transcript (Cell n) ℚ) := decode w (BatchPadding.strip b tr)
  refine ⟨Ω,fin,inh,padded,report,?_⟩
  intro D A hA
  obtain ⟨cost,win⟩ := cert (table A) (fun c => WholeWindow.allowed_bounded hA c.1 c.2)
  have hard (w : Ω) : queryCount (observe padded B A w) ≤ n*n ∧
      (queryCount (observe padded B A w) : ℝ) ≤ q := by
    have same := BatchPadding.count_pad (ask w) (fun _ => table A) hb
    change queryCount (observe padded B A w) = _ at same
    rw [same]
    exact (cost w).2
  refine ⟨hard,fun t => ?_⟩
  let wins : Set Ω := {w | WholeWindow.Good A s t (project (report w (observe padded B A w)) t)}
  have succ : (2/3 : ℝ) ≤ μ.real wins := by
    refine win.trans (measureReal_mono ?_)
    intro w hw
    have same : report w (observe padded B A w) = decode w (run (ask w) (fun _ => table A) b) :=
      BatchPadding.decode_pad (decode w) (ask w) (fun _ => table A) hb
    change WholeWindow.Good A s t (project (report w (observe padded B A w)) t)
    rw [same]
    exact projected_good A s _ t hw
  refine ⟨measurable_of_finite _, Integrable.of_finite, ?_, (Set.toFinite wins).measurableSet, succ⟩
  calc
    (∫ w, (queryCount (observe padded B A w) : ℝ) ∂μ) ≤ ∫ _ : Ω, q ∂μ :=
      integral_mono Integrable.of_finite (integrable_const _) fun w => (hard w).2
    _ = q := by simp

private structure Witness (n : ℕ) [NeZero n] (s : ℝ) (B : ℕ) (q : ℝ) where
  Ω : Type
  fin : Fintype Ω
  inh : Nonempty Ω
  works : letI : MeasurableSpace Ω := ⊤
          ∀ (D : WholeWindow.InputClass) (t : WholeWindow.Task),
            WholeWindow.HasAlgorithm (n:=n) (@PMF.uniformOfFintype Ω fin inh).toMeasure D t s B q

private theorem has_witness {n : ℕ} [NeZero n] {s q : ℝ} {B : ℕ}
    (h : ScannerMain.HasJointAlgorithm n s B q) : Nonempty (Witness n s B q) := by
  obtain ⟨Ω,fin,inh,ask,report,cert⟩ := at_dimension h
  exact ⟨⟨Ω,fin,inh,fun D t => ⟨ask,fun w tr => project (report w tr) t,
    fun A hA => (cert D A hA).2 t⟩⟩⟩

/-- Assemble the positive dimensions with a dimension-specific law.
Dimension zero has no performance requirement in the original model. -/
theorem family (D : WholeWindow.InputClass) (t : WholeWindow.Task) {s : ℝ}
    {B : ℕ} {q : ℕ → ℝ} (h : ∀ n : ℕ, [NeZero n] → ScannerMain.HasJointAlgorithm n s B (q n)) :
    AtBudget D t s B q := by
  let W (k : ℕ) := Classical.choice (has_witness (h (k+1)))
  let law (n : ℕ) : @Measure (W n.pred).Ω ⊤ :=
    letI : MeasurableSpace (W n.pred).Ω := ⊤
    (@PMF.uniformOfFintype _ (W n.pred).fin (W n.pred).inh).toMeasure
  refine ⟨fun n => (W n.pred).Ω,fun _ => ⊤,law,?_,?_⟩
  · intro n
    dsimp [law]
    infer_instance
  · intro n hn
    cases n with
    | zero => omega
    | succ k => exact (W k).works D t

theorem window (D : WholeWindow.InputClass) (t : WholeWindow.Task) (s : ℝ)
    (hs : 0<s) (hs1 : s≤1) :
    AtBudget D t s (2*⌈1/s⌉₊+3) (fun n : ℕ => 426240*n*Real.log (2*(n:ℝ))/s^4) :=
  family D t (fun n _ => ScannerMain.window n hs hs1)

theorem classical_budget (D : WholeWindow.InputClass) (t : WholeWindow.Task) (s γ : ℝ)
    (hs : 0<s) (hs1 : s≤1) (hγ : 0<γ) :
    AtBudget D t s (2*⌈(1+γ)/s⌉₊+1)
      (fun n : ℕ => 426240*n*Real.log (2*(n:ℝ))/((min γ 1)^2*s^2)) :=
  family D t (fun n _ => ScannerMain.classical_all_margins n hs hs1 hγ)

#print axioms at_dimension
#print axioms family
#print axioms window
#print axioms classical_budget
end
end BinaryReduction.ScannerWholeBridge
