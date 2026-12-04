import SingleLog.ZeroBranchPublic
import SingleLog.BatchPadding
import NearModel

/-! The zero-error protocol at the observation interface of §10.
The same random tape and transcript determine both outputs. -/
namespace Paper01.SingleLog.ZeroOriginalModel
open Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel Paper01.Upper
open MeasureTheory
open scoped Classical
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {n : ℕ} [NeZero n]

def Bounded (A : MatrixInput n) : Prop := ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1

/-- Correctness on every tape and expected paid queries on every legal
rational matrix. Both §10 output types use one rule at the same horizon. -/
def Shared (μ : Measure Ω) (n : ℕ) [NeZero n] (s : ℝ) (B : ℕ) (q : ℝ) : Prop :=
  ∃ (ask : Ω → Rule (Cell n) ℚ)
    (v : Ω → Transcript (Cell n) ℚ → NearModel.Output .value n)
    (g : Ω → Transcript (Cell n) ℚ → NearModel.Output .gap n),
    ∀ A : MatrixInput n, Bounded A →
      (∀ w, let tr := observe ask B A w
            tr.length = B ∧ queryCount tr ≤ n*n ∧ NearModel.Good A (s/2) .value (v w tr) ∧
              NearModel.Good A s .gap (g w tr)) ∧
      (∫ w, (queryCount (observe ask B A w) : ℝ) ∂μ) ≤ q

def OriginalTasks (n : ℕ) [NeZero n] (s : ℝ) (B : ℕ) (q : ℝ) : Prop :=
  ∃ (Ω : Type) (fin : Fintype Ω) (inh : Nonempty Ω),
    letI : MeasurableSpace Ω := ⊤
    let μ := (@PMF.uniformOfFintype Ω fin inh).toMeasure
    Shared μ n s B q ∧ NearModel.HasAlgorithm (n:=n) μ .value (s/2) B q ∧
      NearModel.HasAlgorithm (n:=n) μ .gap s B q

omit [NeZero n] in
private theorem binary_bounded {A : MatrixInput n} (h : NearModel.Binary A) : Bounded A := by
  intro i j
  rcases h i j with h | h <;> simp [h]

omit [NeZero n] in
private theorem all_performance [Finite Ω] [MeasurableSingletonClass Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ask : Ω → Rule (Cell n) ℚ}
    {B : ℕ} {A : MatrixInput n} {q : ℝ} {e : Set Ω}
    (cost : (∫ w, (queryCount (observe ask B A w) : ℝ) ∂μ) ≤ q)
    (wins : ∀ w, w ∈ e) : SparseMatching.Performance μ ask B A q e := by
  rw [Set.eq_univ_of_forall wins]
  exact ⟨measurable_of_finite _, Integrable.of_finite, cost, MeasurableSet.univ, by norm_num⟩

theorem marginals [Finite Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {s q : ℝ} {B : ℕ} (h : Shared μ n s B q) :
    NearModel.HasAlgorithm (n:=n) μ .value (s/2) B q ∧
    NearModel.HasAlgorithm (n:=n) μ .gap s B q := by
  obtain ⟨ask,v,g,cert⟩ := h
  constructor
  · refine ⟨ask,v,fun A hA => ?_⟩
    obtain ⟨path,cost⟩ := cert A (binary_bounded hA)
    exact all_performance cost (fun w => (path w).2.2.1)
  · refine ⟨ask,g,fun A hA => ?_⟩
    obtain ⟨path,cost⟩ := cert A (binary_bounded hA)
    exact all_performance cost (fun w => (path w).2.2.2)

private def table (A : MatrixInput n) : RectangleRun.Table n := fun c => A c.1 c.2

private def gapOutput (p : ExactBranch.Report n) : NearModel.Output .gap n :=
  (OutputMatch.lowerModelStrategy p.2.1, OutputMatch.lowerModelStrategy p.2.2)

private theorem same_event (A : MatrixInput n) (s : ℝ) (p : ExactBranch.Report n) :
    ExactBranch.jointGood (table A) s p ↔
      NearModel.Good A (s/2) .value p.1 ∧ NearModel.Good A s .gap (gapOutput p) := Iff.rfl

/-- Padding with empty batches preserves each exact query count, so the
per-input integral transfers at the original real-valued budget. -/
theorem bridge {s q : ℝ} {B : ℕ} (alg : ZeroBranchPublic.HasJointAlgorithm n s B q) :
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
    obtain ⟨path,mean⟩ := cert (table A) (fun c => hA c.1 c.2)
    have unchanged (w : Ω) : report w (observe padded B A w) =
        decode w (run (ask w) (fun _ => table A) b) :=
      BatchPadding.decode_pad (decode w) (ask w) (fun _ => table A) hb
    have paid (w : Ω) :
        queryCount (observe padded B A w) = queryCount (run (ask w) (fun _ => table A) b) :=
      BatchPadding.count_pad (ask w) (fun _ => table A) hb
    constructor
    · intro w
      dsimp only
      rw [paid w, unchanged w]
      exact ⟨run_length _ _ _, (path w).2.1, (same_event A s _).mp (path w).2.2⟩
    · calc
        (∫ w, (queryCount (observe padded B A w) : ℝ) ∂μ)
            = ∫ w, (queryCount (run (ask w) (fun _ => table A) b) : ℝ) ∂μ := by
                simp_rw [paid]
        _ = _ := PrivateTape.uniform_integral _
        _ ≤ q := mean
  exact ⟨Ω,fin,inh,joint,marginals μ joint⟩

theorem joint (n T : ℕ) [NeZero n] (s : ℝ) (hs : 0≤s) (hT : 1<T)
    (hδ : 0<Parameters.excess s T) (hδ₂ : Parameters.excess s T≤2) :
    OriginalTasks n s (2*T-1) (ZeroBranchPublic.expectedCap n T (Parameters.excess s T)) :=
  bridge (ZeroBranchPublic.joint n T s hs hT hδ hδ₂)

theorem window (n : ℕ) [NeZero n] {s : ℝ} (hs : 0<s) (hs1 : s≤1) :
    OriginalTasks n s (2*⌈1/s⌉₊+3) (426240*n*Real.log (2*(n:ℝ))/s^4) :=
  bridge (ZeroBranchPublic.window n hs hs1)

theorem classical_budget (n : ℕ) [NeZero n] {s γ : ℝ} (hs : 0<s)
    (hs1 : s≤1) (hγ : 0<γ) :
    OriginalTasks n s (2*⌈(1+γ)/s⌉₊+1)
      (426240*n*Real.log (2*(n:ℝ))/((min γ 1)^2*s^2)) :=
  bridge (ZeroBranchPublic.classical_all_margins n hs hs1 hγ)

#print axioms bridge
#print axioms joint
#print axioms window
#print axioms classical_budget
end
end Paper01.SingleLog.ZeroOriginalModel
