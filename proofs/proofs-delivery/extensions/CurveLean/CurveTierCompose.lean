import CurveFineReliable
import CurveFineWindow
import CurveLocalizedReport
import DiagAlgorithm
import FrontUpperBridge

/-! Combine the finite rational pilot with the threshold window chosen from
its transcript. The rule and full report are fixed before the input class,
the board, and the requested output projection are chosen. -/
namespace Paper01.CurveTierCompose
open MeasureTheory Adaptive ValueQueryModel PathCollision Upper Upper.IntervalSolver
open BinaryReduction.WholeWindow GapTierPilotScale GapTierTrial
open GapTierCost (x)
noncomputable section

variable {Ω₀ : Type*} [Fintype Ω₀] [MeasurableSpace Ω₀] [MeasurableSingletonClass Ω₀]
  {n R₀ Q₀ : ℕ} [NeZero n] {eps K : ℝ}
  (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
  (ask₀ : Ω₀ → Rule (Cell n) ℚ) (out₀ : Ω₀ → Transcript (Cell n) ℚ → ℝ)
  (widthOK : WidthFacts n K) (margin : error n < width n / 4)
  (S : Scheme n eps K) (trials : CurveFineReliable.Reliable S)
  (pilotPaid : ∀ A : MatrixInput n, Allowed .rational A → ∀ z,
    queryCount (observe ask₀ R₀ A z) ≤ Q₀)
  (pilotGood : ∀ A : MatrixInput n, Allowed .rational A →
    (5/6:ℝ) ≤ μ₀.real {z | Good A (width n / 2) .value (out₀ z (observe ask₀ R₀ A z))})

include widthOK margin trials pilotPaid pilotGood

/-- A common rule, report and pathwise cap simultaneously serve all three tasks.
The probability of joint correctness is at least 3/4 by the two failure bounds. -/
theorem shared :
    let Ω := Ω₀ × GapTierWindow.Tape S.horizon
    let μ := μ₀.prod (GapTierWindow.law S.horizon)
    let R := R₀ + 2*S.horizon
    let Q := Q₀ + FineCost S
    ∃ (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → FrontUpperBridge.Report n),
      ∀ (D : InputClass) (A : MatrixInput n), Allowed D A →
        (∀ z, queryCount (observe ask R A z) ≤ Q) ∧
        (3/4:ℝ) ≤ μ.real {z | Good A (1/x n) .both
          (FrontUpperBridge.readTask .both (out z (observe ask R A z)))} ∧
        ∀ t, SparseMatching.Performance μ ask R A Q
          {z | Good A (1/x n) t (FrontUpperBridge.readTask t (out z (observe ask R A z)))} := by
  classical
  dsimp only
  let T := S.horizon
  let M := mesh n
  let u := width n
  let e := error n
  let s := 1/x n
  let R := R₀ + 2*T
  let Q := Q₀ + FineCost S
  let μ := μ₀.prod (GapTierWindow.law T)
  let fine := GapTierWindow.rule S.centers S.solver S.cut_pos M T u
  let read (c : ℝ) := CurveFineWindow.read S.centers S.solver S.cut_pos M T u c e
    (CurveLocalizedReport.finish c u e M)
  let ask (z : Ω₀ × GapTierWindow.Tape T) :=
    DiagCompose.join R₀ (ask₀ z.1) (out₀ z.1) (fun c => fine c z.2)
  let out (z : Ω₀ × GapTierWindow.Tape T) :=
    DiagCompose.decode (2*T) (out₀ z.1) (fun c => read c z.2)
  refine ⟨ask,out,?_⟩
  intro D A hD
  have hA : Allowed .rational A := allowed_bounded hD
  let B := fun i j => (A i j : ℝ)
  have bounded (i j : Fin n) : B i j ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨lo,hi⟩ := allowed_bounded hD i j
    change 0 ≤ (A i j : ℝ) ∧ (A i j : ℝ) ≤ 1
    exact ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩
  let ready (c : ℝ) := |c-gameValue B| ≤ u/4
  let joint (r : FrontUpperBridge.Report n) := Good A s .both (FrontUpperBridge.readTask .both r)
  have window (c : ℝ) := CurveFineWindow.bounds S.centers S.solver S.cut_pos M T u c e A
    (CurveLocalizedReport.finish c u e M) joint (ready c) (trials A hA)
    (fun h r win => by
      obtain ⟨hg,hv⟩ := CurveLocalizedReport.correct B bounded c u e s M widthOK.mesh_pos
        margin widthOK.precision h r win
      exact ⟨hv,hg⟩)
  let center (z : Ω₀) := out₀ z (observe ask₀ R₀ A z)
  let cost₀ (z : Ω₀) := queryCount (observe ask₀ R₀ A z)
  let cost₁ (c : ℝ) (z : GapTierWindow.Tape T) := queryCount (observe (fine c) (2*T) A z)
  let report (c : ℝ) (z : GapTierWindow.Tape T) := read c z (observe (fine c) (2*T) A z)
  have cost_eq (z : Ω₀ × GapTierWindow.Tape T) :
      queryCount (observe ask R A z) = cost₁ (center z.1) z.2 + cost₀ z.1 :=
    (congrArg queryCount (DiagCompose.run_join R₀ (2*T) (ask₀ z.1) (out₀ z.1)
      (fun c => fine c z.2) (fun p : Cell n => A p.1 p.2))).trans (DiagCompose.paid_append ..)
  have out_eq (z : Ω₀ × GapTierWindow.Tape T) :
      out z (observe ask R A z) = report (center z.1) z.2 :=
    DiagCompose.decode_run R₀ (2*T) (ask₀ z.1) (out₀ z.1) (fun c => fine c z.2)
      (fun c => read c z.2) (fun p : Cell n => A p.1 p.2)
  have cap (z : Ω₀ × GapTierWindow.Tape T) : queryCount (observe ask R A z) ≤ Q := by
    rw [cost_eq, Nat.add_comm]
    exact Nat.add_le_add (pilotPaid A hA z.1) ((window (center z.1)).2.1 z.2)
  have mc : Measurable (fun z => queryCount (observe ask R A z)) := by
    simp_rw [cost_eq]
    apply measurable_from_prod_countable_right
    intro w
    exact (window (center w)).1.add_const (cost₀ w)
  have meas (p : FrontUpperBridge.Report n → Prop) :
      MeasurableSet {z | p (out z (observe ask R A z))} := by
    simp only [out_eq]
    exact DiagGridProb.selected_measurable id (fun _ => (Set.toFinite _).measurableSet)
      (fun w => {v | p (report (center w) v)}) (fun w => (window (center w)).2.2.1 p)
  let W := {z | joint (out z (observe ask R A z))}
  have success : (3/4:ℝ) ≤ μ.real W := by
    have pc : (5/6:ℝ) ≤ μ₀.real {w | ready (center w)} := by
      apply (pilotGood A hA).trans (measureReal_mono ?_)
      intro z hz
      change |center z - gameValue B| ≤ u/2/2 at hz
      change |center z - gameValue B| ≤ u/4
      linarith only [hz]
    have combined := DiagGridProb.finite_coarse μ₀ (GapTierWindow.law T)
      {w | ready (center w)} (fun w => {v | joint (report (center w) v)}) W
      (fun w _ => (window (center w)).2.2.1 joint) (p:=1/6) (q:=1/12) (by norm_num)
      (by norm_num; exact pc)
      (fun w hw => by norm_num; exact (window (center w)).2.2.2 hw)
      (fun w _ v hv => by change joint (out (w,v) (observe ask R A (w,v))); rw [out_eq]; exact hv)
    linarith only [combined]
  refine ⟨cap,success,?_⟩
  intro t
  have ic : Integrable (fun z => (queryCount (observe ask R A z):ℝ)) μ := by
    apply Integrable.of_bound ((measurable_of_countable (fun m : ℕ => (m:ℝ))).comp
      mc).aestronglyMeasurable (Q:ℝ)
    apply Filter.Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (cap z)
  refine ⟨mc,ic,?_,meas (fun r => Good A s t (FrontUpperBridge.readTask t r)),?_⟩
  · calc
      _ ≤ ∫ _ : Ω₀ × GapTierWindow.Tape T, (Q:ℝ) ∂μ :=
        integral_mono ic (integrable_const _) (fun z => Nat.cast_le.mpr (cap z))
      _ = Q := by simp [μ]
  · apply ((by norm_num : (2/3:ℝ) ≤ 3/4).trans success).trans (measureReal_mono ?_)
    intro z hz
    cases t with
    | value => exact hz.1
    | gap => exact hz.2
    | both => exact hz

theorem finite (D : InputClass) (t : Task) :
    DiagAlgorithm.HardAlgorithm (n:=n) (μ₀.prod (GapTierWindow.law S.horizon))
      D t (1/x n) (R₀ + 2*S.horizon) (Q₀ + FineCost S) := by
  obtain ⟨ask,out,h⟩ := shared μ₀ ask₀ out₀ widthOK margin S trials pilotPaid pilotGood
  exact ⟨ask,fun z tr => FrontUpperBridge.readTask t (out z tr),
    fun A hA => ⟨(h D A hA).1,(h D A hA).2.2 t⟩⟩

#print axioms shared
#print axioms finite
end
end Paper01.CurveTierCompose
