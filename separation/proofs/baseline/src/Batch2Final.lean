import Batch2Grid

/-! The remaining input hypothesis is an implementation of the finite-grid
Bayesian experiment, with its raw trajectory identities. The conclusion
is on the actual rational matrix, for one common finite dyadic tape law. -/
namespace Batch2
open Finset BinaryReduction.FrontTwoBatch Paper01.Adaptive Paper01.FirstReadNormalForm
open Paper01.Upper.IntervalSolver
open scoped Classical
noncomputable section
variable {n T B K J : ℕ} {U ε : ℝ} {S M : Type}
variable [NeZero T] [NeZero n]

def success (ε : ℝ) (A : Board n) (b : Answer n) :=
  fullGap (realGame A) b.row b.col ≤ ε ∧
    |Paper01.Upper.IntervalSolver.midpoint b - gameValue (realGame A)| ≤ ε/2

def failure (ε : ℝ) (A : Board n) (b : Answer n) : ℝ :=
  if success ε A b then 0 else 1

def actual (C : Solver n B S M) (m : ℕ) (A : Board n) :=
  run C.rule (fun _ => A) (2*m)

theorem query_bound (h : Parameters n T B K U) (hJ : 0 < J)
    (target : 32768*(U/T) + 2*(1/J:ℝ) ≤ ε)
    (sim : ∀ p, Prob p → Nonempty (Simulator S M (@board n J) p T B K)) :
    ∃ (D : Type) (_ : Fintype D) (k : ℕ) (m : D → ℕ) (C : D → Solver n B S M),
      (∑ t, m t) = 2^k ∧
      (∀ t A, let tr := actual (C t) (cap T B) A
              tr.length = 2*cap T B ∧ (addresses tr).card = queryCount tr ∧
              queryCount tr ≤ min (n^2) (6*n*B*cap T B)) ∧
      ∀ A : Board n, (∀ c, A c ∈ Set.Icc (0:ℚ) 1) →
      E (fun t => (m t:ℝ)/(2:ℝ)^k)
        (fun t => failure ε A ((C t).read (cap T B) (actual (C t) (cap T B) A))) < 1/4 := by
  obtain ⟨D,fd,k,m,C,mass,ok⟩ := finite_program h sim
  let C' := fun t => (C t).localMap (scale J)
  refine ⟨D,fd,k,m,C',mass,?_,?_⟩
  · intro t A
    obtain ⟨l,d,c,_⟩ := (C' t).compile (cap T B) A
    exact ⟨l,d,c⟩
  intro A hA
  refine lt_of_le_of_lt ?_ (ok (grid J A))
  apply sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  dsimp only [actual]
  rw [((C' t).compile (cap T B) A).2.2.2]
  unfold C'
  rw [Machine.result_grid]
  unfold loss
  split
  · rename_i good
    have pass := transfer good.1 (approx hJ hA)
      ((add_le_add good.2 le_rfl).trans target)
    exact le_of_eq (if_pos (show success ε A _ from pass))
  · unfold failure;split <;> norm_num

#print axioms query_bound
end
end Batch2

