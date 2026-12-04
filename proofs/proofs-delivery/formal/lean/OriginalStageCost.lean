import OriginalStageProtocol
import SparseProtocolCost
import RealPromise

/-! Raw entry costs for the causal threshold stage supplied only with the
original rational input, including the public first batch that recovers the
hidden baselines. In small dimensions a repeated full read is allowed here;
the joint cached compiler removes all repeated cells. -/
namespace Paper01.Upper.OriginalStageCost
open Finset SparseCostScale
open scoped Classical
variable {n : ℕ}

theorem initial_count (n d : ℕ) :
    (OriginalStageProtocol.initialCells n d).length ≤ n*(6*d+2) := by
  by_cases fits : 4*d+1 ≤ n
  · simpa [OriginalStageProtocol.initialCells, fits] using SparseInput.baseline_cost d fits
  · have h : n ≤ 6*d+2 := by omega
    simpa [OriginalStageProtocol.initialCells, fits] using Nat.mul_le_mul_left n h

/-- Costs in this theorem charge the *same list-valued plan* that has been
shown causal. The promise and its decomposition are used only to bound the
cost, never to choose the cells. -/
theorem raw_bound [Nonempty (Fin n)] (A : SparseProtocol.Board n) (d : ℕ) (v ε : ℝ)
    (hd : 1 ≤ d) (hε : 0 < ε) (promise : Baseline.RealSparse (fun i j => A (i,j)) d) :
    (↑(∑ t ∈ range (OriginalStageProtocol.length ε),
      (OriginalStageProtocol.plan d v ε A t).length) : ℝ) ≤ costEnvelope n d ε := by
  let X : Baseline.Matrix n := fun i j => A (i,j)
  let k := OriginalStageProtocol.decode d A
  have first : (∑ t ∈ range 1, (OriginalStageProtocol.initialPlan d A t).length) ≤ n*(6*d+2) := by
    simpa [OriginalStageProtocol.initialPlan] using initial_count n d
  have tail : (↑(∑ t ∈ range (SparseProtocol.stageLength ε),
      (SparseProtocol.plan k.1 k.2 v ε d A t).length) : ℝ) ≤
      (if n < 4*d+1 ∨ n < topCount d ε then (n:ℝ)^2 else stageQueries n d ε) := by
    by_cases fit : 4*d+1 ≤ n
    · obtain ⟨r, _⟩ := promise.normalized (by omega) SparseInput.ref
      have dc := (SparseInput.decoded_facts X d r fit).2.2
      apply SparseProtocol.plan_raw_bound A k.1 k.2 v ε d hd hε
      exact dc
    · have small : ¬ SparseProtocol.Fits n d ε := fun h => fit h.1
      have lo : n < 4*d+1 ∨ n < topCount d ε := Or.inl (by omega)
      rw [if_pos lo, SparseProtocol.full_branch_count A k.1 k.2 v ε d small]
      norm_cast
  unfold OriginalStageProtocol.length OriginalStageProtocol.plan
  rw [CausalCompiler.append_cost, Nat.cast_add]
  apply add_le_add _ tail
  exact_mod_cast first

#print axioms raw_bound
end Paper01.Upper.OriginalStageCost
