import SeededStages
import DenseMainSeed
import DenseSeedStage

/-! Realized §4 algorithm, on a common product of unit-interval seeds.
These are the same original rational entry queries and payoff outputs used
in the stage law; the bound holds on every seed, including aborted trials. -/
namespace Paper01.Upper.DenseSeedCausal

open Finset DenseBasicSchedule StageBudget
open scoped Classical
noncomputable section
variable {n : ℕ} [NeZero n]

abbrev Board (n : ℕ) := (Fin n × Fin n) → ℚ

def matrix (A : Board n) (i j : Fin n) : ℝ := A (i,j)

def length (i : ℕ) : ℕ := 1+3*steps i

def start (n : ℕ) [NeZero n] : DenseOuter.State n :=
  some (IntervalSolver.initial (DenseMain.initial n) (DenseMain.initial n))

def draw (ξ : ℝ) (A : Board n) := DenseMainSeed.sample (matrix A) ξ
def advance (ξ : ℝ) (A : Board n) :=
  DenseOuter.advance (matrix A) (1/4) (DenseExplicit.rows n ξ)
    (DenseExplicit.columns n ξ) (DenseExplicit.empirical n ξ)

def plan (s : ℝ) (hs : 0 < s) (u : DenseMainSeed.Seeds s hs) :
    CausalCompiler.Plans (Fin n × Fin n) ℚ :=
  let ξ := DenseExplicit.allowance s hs
  SeededStages.plan (DenseSeedStage.plan ξ) length (draw ξ) (advance ξ)
    (stages s hs) 0 (start n) u

theorem rounds_eq (s : ℝ) (hs : 0 < s) :
    SeededStages.span length (stages s hs) 0 = batches s hs := by
  simp [SeededStages.span_eq, length, batches]

/-- For a fixed realization of the algorithm's own coins, every next batch
depends only on previous replies, and the final output is exactly the random
outcome appearing in the dense success-probability theorem. -/
theorem causal (s : ℝ) (hs : 0 < s) (u : DenseMainSeed.Seeds s hs) :
    CausalCompiler.Causal (fun _ => True) (plan (n:=n) s hs u)
      (fun A => DenseMainSeed.outcome (matrix A) s hs u) (batches s hs) := by
  let ξ := DenseExplicit.allowance s hs
  rw [← rounds_eq]
  exact SeededStages.causal (fun _ => True) (DenseSeedStage.plan ξ) length (draw ξ) (advance ξ)
    (fun i x z => DenseSeedStage.causal ξ i x z)
    (stages s hs) 0 (start n) u

/-- Every possible private tape costs at most the §4 envelope, including
the cost of early-failure branches. -/
theorem raw_bound (s : ℝ) (hs : 0 < s) (u : DenseMainSeed.Seeds s hs) (A : Board n) :
    (∑ t ∈ range (batches s hs), (plan s hs u A t).length) ≤
      queries s hs n (DenseExplicit.allowance s hs) := by
  let ξ := DenseExplicit.allowance s hs
  rw [← rounds_eq]
  have h := SeededStages.raw_bound (fun _ => True) (DenseSeedStage.plan ξ) length (entrySlots n ξ)
    (draw ξ) (advance ξ) (fun i x z D _ => DenseSeedStage.cost ξ i x z D)
    (stages s hs) 0 (start n) u A trivial
  rw [SeededStages.span_eq (entrySlots n ξ)] at h
  simpa only [plan, ξ, zero_add, queries] using h

#print axioms causal
#print axioms raw_bound
end
end Paper01.Upper.DenseSeedCausal

