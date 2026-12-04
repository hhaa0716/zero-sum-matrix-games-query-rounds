import GapEndModel
import GapEndLowerFinite

/-! The paid upper solver instantiated on exactly the shrinking binary
promise tested by the lower construction, with its original absolute-error
event, probability space and expected-cost fields. -/
namespace Paper01.GapEndModelCap
open MeasureTheory Adaptive ValueQueryModel Upper.IntervalSolver
open GapEndLaw GapEndLowerFinite GapEndModel
noncomputable section

private theorem radius_two (n : ℕ) (hy : 4 ≤ Real.log (Real.log n)) : 2 ≤ GapEndResult.radius n :=
  Real.le_sqrt_of_sq_le (by simpa only [show (2:ℝ)^2 = 4 by norm_num] using hy)

theorem bounds (n : ℕ) (hx : 200000 ≤ Real.log n) (hy : 4 ≤ Real.log (Real.log n)) :
    ((rounds n 2+1:ℕ):ℝ) ≤ 12004*Real.log n/Real.log (Real.log n)+1 ∧
    (budget n 2:ℝ) ≤ 160000*(n:ℝ)*(Real.log n)^2*Real.sqrt (Real.log n) := by
  have h := GapEndModel.bounds n 2 hx (by linarith) (by norm_num) (radius_two n hy)
  constructor
  · convert h.1 using 1
    ring
  · convert h.2 using 1
    ring

theorem algorithm (n : ℕ) [NeZero n] (hx : 200000 ≤ Real.log n) (hy : 4 ≤ Real.log (Real.log n)) :
    EndpointAlgorithm (law n 2) n (Real.log n) (1/(Real.log n-1))
      (rounds n 2+1) (budget n 2) := by
  let x := Real.log n
  let _ : IsProbabilityMeasure (law n 2) := GapEndResult.probability 2
  refine ⟨askP n 2,fun u tr => midpoint (outP n 2 u tr),?_⟩
  intro A binary band
  have bd (i j : Fin n) : A i j ∈ Set.Icc (0:ℚ) 1 := by
    rcases binary i j with h|h <;> rw [h] <;> norm_num
  have cap : 1/(x-1) ≤ 2/x := by
    apply (div_le_div_iff₀ (show 0<x-1 by dsimp [x]; linarith)
      (show 0<x by dsimp [x]; linarith)).2
    dsimp [x]
    linarith
  have v : min (value A) (1-value A) ≤ 2/x := (min_le_left _ _).trans (band.2.trans cap)
  have both := GapEndModel.performance A 2 bd hx (by linarith) (by norm_num) (radius_two n hy) v
  have hh : (1/x)/2 = 1/(2*x) := by rw [div_div, mul_comm x]
  refine ⟨both.mcost,both.icost,both.cost,?_,?_⟩
  · change MeasurableSet {u : Tape n 2 | |midpoint (outP n 2 u (observe (askP n 2) (rounds n 2+1) A u)) -
        value A| ≤ 1/(2*x)}
    simp only [output]
    exact GapEndResult.output_meas (board A) 2 (fun out => |midpoint out-value A| ≤ 1/(2*x))
  · apply both.win.trans
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro u hu
    change |midpoint (outP n 2 u (observe (askP n 2) (rounds n 2+1) A u)) - value A| ≤ 1/(2*x)
    rw [←hh]
    exact hu.2

#print axioms algorithm
#print axioms bounds
end
end Paper01.GapEndModelCap
