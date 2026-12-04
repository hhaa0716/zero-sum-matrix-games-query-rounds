import SingleLog.ScannerMain
import SingleLog.BatchPadding
import CrossOriginalModel

/-! The single-logarithmic protocol in the private-coin entry-query model
of §10. Both marginal decoders read the very same original-model transcript.
Empty padding extends the one-batch full-read branch to the public horizon. -/
namespace Paper01.SingleLog.ScannerOriginalModel
open Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel Paper01.Upper
open MeasureTheory
open scoped Classical
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {n : ℕ} [NeZero n]

/-- A single original-model query rule and the two projections of its report.
Both events in the last field are tested on the same tape and transcript. -/
def Shared (μ : Measure Ω) (n : ℕ) [NeZero n] (s : ℝ) (B : ℕ) (q : ℝ) : Prop :=
  ∃ (ask : Ω → Rule (Cell n) ℚ)
    (v : Ω → Transcript (Cell n) ℚ → NearModel.Output .value n)
    (g : Ω → Transcript (Cell n) ℚ → NearModel.Output .gap n),
    ∀ A : MatrixInput n, NearModel.Binary A →
      (∀ w, queryCount (observe ask B A w) ≤ n*n ∧ (queryCount (observe ask B A w) : ℝ) ≤ q) ∧
      SparseMatching.Performance μ ask B A q
        {w | NearModel.Good A (s/2) .value (v w (observe ask B A w)) ∧
             NearModel.Good A s .gap (g w (observe ask B A w))}

/-- The coin law may depend on the public dimension and tolerances. -/
def OriginalTasks (n : ℕ) [NeZero n] (s : ℝ) (B : ℕ) (q : ℝ) : Prop :=
  ∃ (Ω : Type) (fin : Fintype Ω) (inh : Nonempty Ω),
    letI : MeasurableSpace Ω := ⊤
    let μ := (@PMF.uniformOfFintype Ω fin inh).toMeasure
    Shared μ n s B q ∧ NearModel.HasAlgorithm (n:=n) μ .value (s/2) B q ∧
      NearModel.HasAlgorithm (n:=n) μ .gap s B q

omit [NeZero n] in
private theorem relax_event [Finite Ω] [MeasurableSingletonClass Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ask : Ω → Rule (Cell n) ℚ}
    {B : ℕ} {A : MatrixInput n} {q : ℝ} {p e : Set Ω}
    (h : SparseMatching.Performance μ ask B A q p) (sub : p ⊆ e) :
    SparseMatching.Performance μ ask B A q e :=
  ⟨h.mcost,h.icost,h.cost,(Set.toFinite e).measurableSet,h.win.trans (measureReal_mono sub)⟩

theorem marginals [Finite Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s q : ℝ} {B : ℕ} (h : Shared μ n s B q) :
    NearModel.HasAlgorithm (n:=n) μ .value (s/2) B q ∧
    NearModel.HasAlgorithm (n:=n) μ .gap s B q := by
  obtain ⟨ask,v,g,good⟩ := h
  exact ⟨⟨ask,v,fun A hA => relax_event (good A hA).2 (fun _ h => h.1)⟩,
    ⟨ask,g,fun A hA => relax_event (good A hA).2 (fun _ h => h.2)⟩⟩

private def table (A : MatrixInput n) : RectangleRun.Table n := fun c => A c.1 c.2

omit [NeZero n] in
private theorem unit_table {A : MatrixInput n} (hA : NearModel.Binary A) (c : RectangleRun.Cell n) :
    0 ≤ table A c ∧ table A c ≤ 1 := by
  rcases hA c.1 c.2 with h | h <;> simp [table,h]

private def gapOutput (p : ExactBranch.Report n) : NearModel.Output .gap n :=
  (OutputMatch.lowerModelStrategy p.2.1, OutputMatch.lowerModelStrategy p.2.2)

private theorem same_event (A : MatrixInput n) (s : ℝ) (p : ExactBranch.Report n) :
    ExactBranch.jointGood (table A) s p ↔
      NearModel.Good A (s/2) .value p.1 ∧ NearModel.Good A s .gap (gapOutput p) := Iff.rfl

/-- No rounding of the real cost bound is needed. Restricting to binary
inputs supplies precisely the hypothesis of the two original §10 tasks. -/
theorem bridge {s q : ℝ} {B : ℕ} (alg : ScannerMain.HasJointAlgorithm n s B q) :
    OriginalTasks n s B q := by
  obtain ⟨Ω,fin,inh,b,ask,decode,hb,cert⟩ := alg
  let : Fintype Ω := fin
  let : Nonempty Ω := inh
  let : MeasurableSpace Ω := ⊤
  let : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  let μ := (PMF.uniformOfFintype Ω).toMeasure
  let padded (w : Ω) := BatchPadding.pad (ask w) b
  let report (w : Ω) (tr : Transcript (Cell n) ℚ) := decode w (BatchPadding.strip b tr)
  have joint : Shared μ n s B q := by
    refine ⟨padded, fun w tr => (report w tr).1, fun w tr => gapOutput (report w tr), ?_⟩
    intro A hA
    obtain ⟨cost,win⟩ := cert (table A) (unit_table hA)
    have unchanged (w : Ω) : report w (observe padded B A w) =
        decode w (run (ask w) (fun _ => table A) b) :=
      BatchPadding.decode_pad (decode w) (ask w) (fun _ => table A) hb
    have paid (w : Ω) :
        queryCount (observe padded B A w) = queryCount (run (ask w) (fun _ => table A) b) :=
      BatchPadding.count_pad (ask w) (fun _ => table A) hb
    have hard (w : Ω) : queryCount (observe padded B A w) ≤ n*n ∧
        (queryCount (observe padded B A w) : ℝ) ≤ q := by
      rw [paid w]
      exact (cost w).2
    let wins : Set Ω := {w | NearModel.Good A (s/2) .value (report w (observe padded B A w)).1 ∧
      NearModel.Good A s .gap (gapOutput (report w (observe padded B A w)))}
    have succ : (2/3 : ℝ) ≤ μ.real wins := by
      refine win.trans (measureReal_mono ?_)
      intro w hw
      change NearModel.Good A (s/2) .value _ ∧ NearModel.Good A s .gap _
      rw [unchanged]
      exact (same_event A s _).mp hw
    have perf := BinaryReduction.CrossOriginalModel.performance_of_pathwise μ padded B A
      (n*n) wins (fun w => (hard w).1) succ
    refine ⟨hard,perf.mcost,perf.icost,?_,perf.mwin,perf.win⟩
    calc
      (∫ w, (queryCount (observe padded B A w) : ℝ) ∂μ) ≤ ∫ _ : Ω, q ∂μ :=
        integral_mono perf.icost (integrable_const _) (fun w => (hard w).2)
      _ = q := by simp
  exact ⟨Ω,fin,inh,joint,marginals μ joint⟩

theorem window (n : ℕ) [NeZero n] {s : ℝ} (hs : 0<s) (hs1 : s≤1) :
    OriginalTasks n s (2*⌈1/s⌉₊+3) (426240*n*Real.log (2*(n:ℝ))/s^4) :=
  bridge (ScannerMain.window n hs hs1)

theorem classical_budget (n : ℕ) [NeZero n] {s γ : ℝ} (hs : 0<s)
    (hs1 : s≤1) (hγ : 0<γ) :
    OriginalTasks n s (2*⌈(1+γ)/s⌉₊+1)
      (426240*n*Real.log (2*(n:ℝ))/((min γ 1)^2*s^2)) :=
  bridge (ScannerMain.classical_all_margins n hs hs1 hγ)

#print axioms bridge
#print axioms window
#print axioms classical_budget
end
end Paper01.SingleLog.ScannerOriginalModel
