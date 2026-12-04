import DegreeTwoExecutor
import ZeroError
import Mathlib.Probability.Distributions.Bernoulli

/-! Appendix K.3, the matching upper bound at arbitrary success probability.
The true outcome of a Bernoulli tape reads the entire matrix in one batch.
The other outcome requests an empty list and uses the very same decoder. -/
namespace Paper01.ExtensionCheck.RectOneBatchUpper

open Adaptive Upper Upper.IntervalSolver MeasureTheory ProbabilityTheory
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def ask (w : Bool) : Rule (I × J) ℚ := fun _ _ => if w then Finset.univ.toList else []

def record (A : I → J → ℚ) (w : Bool) : Transcript (I × J) ℚ :=
  run (ask w) (fun _ => Function.uncurry A) 1

theorem charge (A : I → J → ℚ) (w : Bool) :
    queryCount (record A w) = if w then Fintype.card I * Fintype.card J else 0 := by
  cases w <;> simp [record, Adaptive.run, ask, queryCount, Fintype.card_prod]

def restored (h : Transcript (I × J) ℚ) : I → J → ℚ :=
  fun i j => DegreeTwoExecutor.decode (h.headD []) (i,j)

theorem complete_record (A : I → J → ℚ) : restored (record A true) = A := by
  funext i j
  exact (DegreeTwoExecutor.decode_observed (Function.uncurry A)
    Finset.univ (i,j) (Finset.mem_univ _)).symm

variable [Nonempty I] [Nonempty J]

def output (h : Transcript (I × J) ℚ) : State I J :=
  ZeroError.verify (fun i j => (restored h i j : ℝ)) 0 none

def joint (A : I → J → ℚ) (s : ℝ) (h : Transcript (I × J) ℚ) : Prop :=
  let r := output h
  let R := fun i j => (A i j : ℝ)
  |midpoint r - gameValue R| ≤ s/2 ∧ fullGap R r.row r.col ≤ s

theorem correct (A : I → J → ℚ) (s : ℝ) (hs : 0 ≤ s) :
    joint A s (record A true) := by
  unfold joint output
  rw [complete_record]
  have h := ZeroError.verify_always_correct (fun i j => (A i j : ℝ)) 0 le_rfl none
  exact ⟨h.2.trans (by linarith), h.1.trans hs⟩

/-- A single rule works on every matrix for each prescribed success probability.
The actual simultaneous-success event contains the all-read tape. The charged
list has no duplicate cells and its expected length is exactly p times the area. -/
theorem one_batch (p : unitInterval) (s : ℝ) (hs : 0 ≤ s) (A : I → J → ℚ) :
    let μ := bernoulliMeasure true false p
    let win := {w | joint A s (record A w)}
    MeasurableSet win ∧ (p : ℝ) ≤ μ.real win ∧
    Integrable (fun w => (queryCount (record A w) : ℝ)) μ ∧
    (∫ w, (queryCount (record A w) : ℝ) ∂μ) = p * ((Fintype.card I : ℝ) * Fintype.card J) := by
  classical
  dsimp only
  refine ⟨MeasurableSet.of_discrete, ?_, integrable_bernoulliMeasure _ _ _ _, ?_⟩
  · have hp : (bernoulliMeasure true false p).real {true} = (p : ℝ) :=
      bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton _) (by simp) (by simp)
    rw [← hp]
    exact measureReal_mono (by simpa using correct A s hs) (measure_ne_top _ _)
  · rw [integral_bernoulliMeasure]
    simp [charge]

#print axioms one_batch
end
end Paper01.ExtensionCheck.RectOneBatchUpper
