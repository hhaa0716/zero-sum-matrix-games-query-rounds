import GapEndLowerEmulate
import NearRiskTrace
import NearRiskCore

/-! Expected-work lower bounds for any public single-cell transformation
of the two nested-column families. The transformation may repeat addresses
and may ignore its input at some addresses. The randomized algorithm's
success and expected work are assumed only on the transformed boards. -/
namespace Paper01.FareyHardRisk
open Adaptive NearBoards NearSimulation ValueQueryModel MeasureTheory
open scoped Classical

variable {n N r : ℕ}

/-- Count the accepted outputs on weak/strong pairs after pulling the query
rule back to the original boards. Capping takes place on the base rule,
after exact transfer of the original cost and original success event. -/
theorem comparison (sizes : ℕ → ℕ) (h : Thresholds N r sizes) (hrN : r < N)
    (R : ℕ) (deadline : R ≤ 2*r-1) (p : ℝ) (hp : 0 ≤ p)
    (ratio : ∀ a < r, (r:ℝ)/((N-r:ℕ):ℝ)*(sizes (a+1):ℝ)/(sizes a:ℝ) ≤ p)
    (G : Bool → World N → MatrixInput n) (addr : Cell n → Cell N) (mask : Cell n → ℚ → ℚ)
    (cells : ∀ b w c, G b w c.1 c.2 = mask c (real r sizes b w (addr c)))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (q : ℝ) (ask : Ω → Rule (Cell n) ℚ) {α : Type*}
    (out : Ω → Transcript (Cell n) ℚ → α) (good : Bool → World N → α → Prop)
    (separate : ∀ w z, good false w z → ¬ good true w z)
    (perf : ∀ b v, Upper.SparseMatching.Performance μ ask R (G b v) q
      {ω | good b v (out ω (observe ask R (G b v) ω))}) :
    0 ≤ q ∧ (7/12:ℝ) ≤ 1/2 + (⌈12*q⌉₊:ℝ)*p := by
  classical
  let F (i : Bool × World N) := board r sizes i.2.1 i.2.2 i.1
  let small (ω : Ω) := GapEndLowerEmulate.translate addr mask (ask ω)
  let recover (ω : Ω) : Transcript (Cell N) ℚ → Transcript (Cell n) ℚ :=
    GapEndLowerEmulate.restore mask (ask ω)
  let win (i : Bool × World N) (ω : Ω) (tr : Transcript (Cell N) ℚ) :=
    good i.1 i.2 (out ω (recover ω tr))
  apply GapEndLowerEmulate.restricted_transfer μ q R F small win
  · intro i
    have same (ω : Ω) : recover ω (observe small R (F i) ω) =
        observe ask R (G i.1 i.2) ω :=
      GapEndLowerEmulate.observe_restore addr mask ask R (F i) (G i.1 i.2) (cells i.1 i.2) ω
    have transferred := GapEndLowerEmulate.performance addr mask ask R (F i) (G i.1 i.2)
      q _ (cells i.1 i.2) (perf i.1 i.2)
    simpa only [win, same] using transferred
  · intro ω
    let B := ⌈12*q⌉₊
    let result (b : Bool) (w : World N) :=
      out ω (recover ω (run (capped (small ω) B) (fun _ => real r sizes b w) R))
    apply NearRiskCore.bit_bound (NearRisk.badWorlds r sizes R B (small ω))
      (fun b w => good b w (result b w)) ((B:ℝ)*p)
      (NearRisk.risk_trace r sizes h hrN R B deadline p hp ratio (small ω))
    intro w safe weak strong
    have same : result false w = result true w := congrArg (fun tr => out ω (recover ω tr))
      ((NearRisk.agrees h R B deadline (small ω) w safe false).symm.trans
        (NearRisk.agrees h R B deadline (small ω) w safe true))
    exact separate w _ weak (same.symm ▸ strong)

/-- Specialization to value estimation with absolute error ε. Both values
may vary with the world as long as its paired intervals are disjoint. -/
theorem value [NeZero n] (sizes : ℕ → ℕ) (h : Thresholds N r sizes) (hrN : r < N)
    (R : ℕ) (deadline : R ≤ 2*r-1) (p : ℝ) (hp : 0 ≤ p)
    (ratio : ∀ a < r, (r:ℝ)/((N-r:ℕ):ℝ)*(sizes (a+1):ℝ)/(sizes a:ℝ) ≤ p)
    (G : Bool → World N → MatrixInput n) (addr : Cell n → Cell N) (mask : Cell n → ℚ → ℚ)
    (cells : ∀ b w c, G b w c.1 c.2 = mask c (real r sizes b w (addr c)))
    (ε : ℝ) (separated : ∀ w, 2*ε <
      Upper.IntervalSolver.gameValue (fun i j => (G true w i j : ℝ)) -
      Upper.IntervalSolver.gameValue (fun i j => (G false w i j : ℝ)))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (q : ℝ) (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → ℝ)
    (perf : ∀ b v, Upper.SparseMatching.Performance μ ask R (G b v) q
      {ω | NearModel.Good (G b v) ε .value (out ω (observe ask R (G b v) ω))}) :
    0 ≤ q ∧ (7/12:ℝ) ≤ 1/2 + (⌈12*q⌉₊:ℝ)*p :=
  comparison sizes h hrN R deadline p hp ratio G addr mask cells μ q ask out
    (fun b w z => NearModel.Good (G b w) ε .value z)
    (fun w _ => Adaptive.not_correct_for_both (separated w)) perf

#print axioms comparison
#print axioms value
end Paper01.FareyHardRisk
