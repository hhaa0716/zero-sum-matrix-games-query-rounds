import DenseOuter
import DenseExplicit
import DensePathCost

/-! The §4 general-matrix solver instantiated at its fixed a=1/4,
including the same row, cover, empirical, and stopping choices used by the
entry and batch budget envelopes. -/
namespace Paper01.Upper.DenseMain

open Finset Filter StageBudget DenseExplicit DenseBasicSchedule DenseStage
noncomputable section

variable {n : ℕ} [NeZero n]

/-- All trials start from the same dimension-only pair of pure actions. -/
def initial (n : ℕ) [NeZero n] : IntervalSolver.Mix (Fin n) :=
  ⟨Pi.single (0 : Fin n) 1, single_mem_stdSimplex ℝ _⟩

def risk (A : Matrix n) (s : ℝ) (hs : 0 < s) : ℝ :=
  let ξ := allowance s hs
  DenseOuter.probability A s hs (1/4) (rows n ξ) (columns n ξ) (empirical n ξ)
    (initial n) (initial n)

theorem inner_steps (j : ℕ) :
    DenseTrialOutcome.innerSteps (tolerance j) (1/4) = steps j := by
  simp only [DenseTrialOutcome.innerSteps, steps, show 2*(8/(1/4:ℝ)) = 64 by norm_num]

/-- For every input, the probability that no correct answer is returned
is at most 1/6. Correctness here tests both the actual full gap and the
midpoint error against the actual finite zero-sum value. -/
theorem failure_le (A : Matrix n) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (s : ℝ) (hs : 0 < s) : risk A s hs ≤ 1/6 := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  let ξ := allowance s hs
  obtain ⟨hξ, hξ1⟩ := allowance_range s hs
  have stage := fun j => stage_parameters (ξ := ξ) hn hξ j
  have pr := DenseOuter.failure_bound A hA s hs (1/4) ξ (by norm_num) hξ hξ1
    (rows n ξ) (columns n ξ) (empirical n ξ) (initial n) (initial n)
    (fun j _ => (stage j).1) (fun j _ => (stage j).2.1)
    (fun j _ => by simpa only [Nat.cast_add, Nat.cast_one] using (stage j).2.2)
  apply pr.trans
  simpa only [inner_steps] using total_failure s hs

/-- The query allowances use this solver's counts at all dimensions.
The probability is inputwise and the batch coefficient is absolute. -/
theorem basic_dense_bounds (s : ℝ) (hs : 0 < s) (h1 : s < 1) :
    (∀ (n : ℕ) [NeZero n] (A : Matrix n), (∀ i j, A i j ∈ Set.Icc (0:ℝ) 1) →
      risk A s hs ≤ 1/6) ∧
    (batches s hs : ℝ) ≤
      (28 * (Real.sqrt (8/5) / (Real.sqrt (8/5)-1)) * Real.sqrt 8) / Real.sqrt s ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (queries s hs n (allowance s hs):ℝ) ≤ C*((n:ℝ)^(3/2:ℝ)*Real.log (2*(n:ℝ))) := by
  refine ⟨?_, costs s hs h1⟩
  intro n _ A hA
  exact failure_le A hA s hs

/-- Charge every cell in the instrumented queries on each complete branch,
with the same empirical, survey and cover allocations as the success law.
This uniform statement permits the actual thresholds and paths to depend
on the entire preceding history. -/
theorem protocol_cost (s : ℝ) (hs : 0 < s) (A : Matrix n)
    (v : ℕ → ℝ) (p : ∀ j, DensePathCost.StagePath n (allowance s hs) j) :
    let reads := fun j => (DensePathCost.execPath A j (v j) (p j)).2
    (∑ j ∈ range (stages s hs), DenseBasicTrace.spent (reads j)) ≤
        queries s hs n (allowance s hs) ∧
      (∑ j ∈ range (stages s hs), (reads j).length) ≤ batches s hs :=
  DensePathCost.all_path_cost s hs (allowance s hs) A v p

#print axioms basic_dense_bounds
#print axioms protocol_cost
end
end Paper01.Upper.DenseMain
