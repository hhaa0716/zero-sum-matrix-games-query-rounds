import Batch2Exists

/-! End-to-end finite parameter guarantee. -/
namespace Batch2
open Finset BinaryReduction.FrontTwoBatch Paper01.Adaptive Paper01.FirstReadNormalForm
open Paper01.Upper.IntervalSolver
open scoped Classical
noncomputable section
variable {n T B K J : ℕ} {U ε : ℝ}
variable [NeZero T] [NeZero n]

theorem unconditional_query_bound (h : Parameters n T B K U) (hJ : 0 < J)
    (target : 32768*(U/T) + 2*(1/J:ℝ) ≤ ε) :
    ∃ (D : Type) (_ : Fintype D) (k : ℕ) (m : D → ℕ) (C : D → Solver n B (Grid n J) (Grid n J)),
      (∑ t, m t) = 2^k ∧
      (∀ t A, let tr := actual (C t) (cap T B) A
              tr.length = 2*cap T B ∧ (addresses tr).card = queryCount tr ∧
              queryCount tr ≤ min (n^2) (6*n*B*cap T B)) ∧
      ∀ A : Board n, (∀ c, A c ∈ Set.Icc (0:ℚ) 1) →
      E (fun t => (m t:ℝ)/(2:ℝ)^k)
        (fun t => failure ε A ((C t).read (cap T B) (actual (C t) (cap T B) A))) < 1/4 :=
  query_bound h hJ target (fun _ hp => Run.for_prior _ h.b h.k (board_unit hJ) hp)

#print axioms unconditional_query_bound
end
end Batch2

