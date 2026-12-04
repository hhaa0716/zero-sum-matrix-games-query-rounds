import GapEndLaw
import GapEndBudget
import GapEndDualReport

/-! The two-sided rule uses the dimension and a public radius parameter d.
At either promised endpoint it returns a certified approximate saddle
and a value estimate. Its hard costs apply to all inputs and all tapes;
the same measurable event witnesses both guarantees. -/
namespace Paper01.GapEndResult
open BinaryReduction.FrontTwoBatch GapEndRates GapEndImplemented
open Upper.IntervalSolver GapEndLaw MeasureTheory
noncomputable section
variable {n : ℕ} [NeZero n]

def radius (n : ℕ) : ℝ := Real.sqrt (Real.log (Real.log n))

omit [NeZero n] in
theorem probability (d : ℝ) : IsProbabilityMeasure (law n d) := by
  unfold law
  infer_instance

def rule (n : ℕ) [NeZero n] {d : ℝ} (u : Tape n d) :=
  GapEndDualPaid.policy n (phases (Real.log n) d) (pool (Real.log n))
    (block (Real.log n)) (steps (Real.log n) d) (t d) u

def record (A : Board n) {d : ℝ} (u : Tape n d) :=
  Adaptive.run (ask (rule n u)) (fun _ => A) (2*phases (Real.log n) d)

def decoder (n : ℕ) [NeZero n] {d : ℝ} (u : Tape n d)
    (tr : Adaptive.Transcript (Cell n) ℚ) :=
  GapEndDualReport.answer (phases (Real.log n) d) (pool (Real.log n))
    (block (Real.log n)) (steps (Real.log n) d) (t d) u tr

theorem resourceAt (A : Board n) {d : ℝ} (u : Tape n d) (hx : 200000 ≤ Real.log n)
    (hy : 1 ≤ Real.log (Real.log n)) (hd : 1 ≤ d) (hd' : d ≤ radius n) :
    ((record A u).length:ℝ) ≤ 6002*d*Real.log n/Real.log (Real.log n) ∧
    ((Adaptive.queryCount (record A u)):ℝ) ≤
      80000*(n:ℝ)*d*(Real.log n)^2*Real.sqrt (Real.log n) := by
  let x := Real.log n
  obtain ⟨hr,hc,_⟩ := GapEndDualPaid.actual A (t d) (steps x d) (block x) (phases x d) u
  obtain ⟨hB,hQ⟩ := GapEndBudget.parametric n x d hx hy hd hd'
  have len : (record A u).length = 2*phases x d := hr
  have pq : Adaptive.queryCount (record A u) ≤ phases x d*(2*n*pool x+2*n*block x) :=
    hc.trans (min_le_right _ _)
  constructor
  · rw [len,Nat.cast_mul,Nat.cast_ofNat]
    exact hB
  · exact (show ((Adaptive.queryCount (record A u)):ℝ) ≤
        (↑(phases x d*(2*n*pool x+2*n*block x)):ℝ) by exact_mod_cast pq).trans hQ

/-- The transcript length and charged count hold pathwise, even away
from the endpoint promise and on unsuccessful random tapes. -/
theorem resource (A : Board n) (u : Tape n (radius n)) (hx : 200000 ≤ Real.log n)
    (hy : 1 ≤ Real.log (Real.log n)) :
    ((record A u).length:ℝ) ≤ 6002*Real.log n/radius n ∧
    Adaptive.queryCount (record A u) ≤ n^2 ∧
    ((Adaptive.queryCount (record A u)):ℝ) ≤ 80000*(n:ℝ)*(Real.log n)^3 := by
  let x := Real.log n
  let d := radius n
  obtain ⟨hr,hc,_⟩ := GapEndDualPaid.actual A (t d) (steps x d) (block x) (phases x d) u
  obtain ⟨hb,_,hq⟩ := GapEndBudget.rates n x hx hy
  have len : (record A u).length = 2*phases x d := hr
  have paid : Adaptive.queryCount (record A u) ≤
      min (n^2) (phases x d*(2*n*pool x+2*n*block x)) := hc
  refine ⟨?_,paid.trans (min_le_left _ _),?_⟩
  · rw [len, Nat.cast_mul, Nat.cast_ofNat]
    exact hb
  · have pq := paid.trans (min_le_right _ _)
    exact (show ((Adaptive.queryCount (record A u)):ℝ) ≤
        (↑(phases x d*(2*n*pool x+2*n*block x)):ℝ) by exact_mod_cast pq).trans hq

private theorem either_width (A : Board n) (hA : ∀ i j, raw A i j ∈ Set.Icc (0:ℝ) 1)
    {d : ℝ} (u : Tape n d) (D : Board n) (side : D = GapEndDual.low A ∨ D = GapEndDual.high A)
    (hg : ∃ hp : 0 < (hist (raw D) d u).length,
      width (GapEndRead.state (raw D) (hist (raw D) d u) hp) ≤ 1/Real.log n) :
    let out := decoder n u (record A u)
    fullGap (raw A) out.row out.col ≤ 1/Real.log n ∧
      |midpoint out-gameValue (raw A)| ≤ (1/Real.log n)/2 := by
  let x := Real.log n
  let T := steps x d
  let m := block x
  let H := phases x d
  obtain ⟨valid,wh⟩ := GapEndDualReport.chosen A hA (t d) T m H u
  apply output_guarantee valid
  rw [wh,GapEndDualPaid.outputs]
  obtain ⟨hp,size⟩ := hg
  have wd : width (GapEndObservable.report
      (truth D (GapEndDualPaid.history D (t d) T m H u))) ≤ 1/x := by
    change width (GapEndObservable.report (truth D (hist (raw D) d u))) ≤ 1/x
    rw [GapEndObservable.report_truth D _ hp]
    exact size
  rcases side with rfl|rfl
  · exact (min_le_left _ _).trans wd
  · exact (min_le_right _ _).trans wd

/-- The promised side may vary with the input, which is never given to
the sampling rule. The good tape set has mass at least five sixths. -/
theorem successAt (A : Board n) (hA : ∀ i j, raw A i j ∈ Set.Icc (0:ℝ) 1) {d : ℝ}
    (hx : 200000 ≤ Real.log n) (hy : 1 ≤ Real.log (Real.log n))
    (d1 : 1 ≤ d) (dmax : d ≤ radius n)
    (hv : min (gameValue (raw A)) (1-gameValue (raw A)) ≤ d/Real.log n) :
    ∃ E : Set (Tape n d), MeasurableSet E ∧ 5/6 ≤ (law n d).real E ∧
      ∀ u ∈ E, let out := decoder n u (record A u)
        fullGap (raw A) out.row out.col ≤ 1/Real.log n ∧
          |midpoint out-gameValue (raw A)| ≤ (1/Real.log n)/2 := by
  have pick : ∃ D : Board n, (D = GapEndDual.low A ∨ D = GapEndDual.high A) ∧
      (∀ i j, raw D i j ∈ Set.Icc (0:ℝ) 1) ∧
      gameValue (GapEndRead.trans (raw D)) ≤ d/Real.log n := by
    rcases min_le_iff.mp hv with hl|hr
    · exact ⟨GapEndDual.low A,Or.inl rfl,fun i j => hA j i,hl⟩
    · refine ⟨GapEndDual.high A,Or.inr rfl,?_,?_⟩
      · intro i j
        have sym := GapEndSymmetry.dual_bounded hA j i
        rw [← GapEndDualReport.high_eq] at sym
        exact sym
      · rw [GapEndDualReport.high_eq,GapEndSymmetry.value_dual]
        exact hr
  obtain ⟨D,side,bd,val⟩ := pick
  obtain ⟨meas,mass,w⟩ := single (raw D) hx hy d1 dmax bd val
  refine ⟨_,meas,mass,?_⟩
  intro u hu
  exact either_width A hA u D side (w u hu)

theorem success (A : Board n) (hA : ∀ i j, raw A i j ∈ Set.Icc (0:ℝ) 1)
    (hx : 200000 ≤ Real.log n) (hy : 1 ≤ Real.log (Real.log n))
    (hv : min (gameValue (raw A)) (1-gameValue (raw A)) ≤ radius n/Real.log n) :
    ∃ E : Set (Tape n (radius n)), MeasurableSet E ∧ 5/6 ≤ (law n (radius n)).real E ∧
      ∀ u ∈ E, let out := decoder n u (record A u)
        fullGap (raw A) out.row out.col ≤ 1/Real.log n ∧
          |midpoint out-gameValue (raw A)| ≤ (1/Real.log n)/2 :=
  successAt A hA hx hy (Real.one_le_sqrt.mpr hy) (le_refl _) hv

#print axioms resource
#print axioms success
#print axioms resourceAt
#print axioms successAt
end
end Paper01.GapEndResult
