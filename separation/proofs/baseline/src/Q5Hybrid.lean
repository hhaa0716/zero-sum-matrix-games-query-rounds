import S3End
import Edge2StairDepth

namespace Review
open Finset Batch2 Paper01.Upper.IntervalSolver
open scoped Classical
noncomputable section
variable {n : ℕ}
def Hybrid (δ : ℝ) (rows cols : Finset (Fin n)) (A : Fin n → Fin n → ℝ)
    (x : Answer n) : Prop :=
  |x.lo - gameValue A| ≤ δ ∧
  (∀ i ∈ rows, mean x.col (A i) ≤ x.lo+δ) ∧
  (∀ j ∈ cols, x.lo-δ ≤ mean x.row (fun i => A i j)) ∧
  ((univ.filter fun i => x.lo+δ < mean x.col (A i)).card:ℝ) ≤ (n:ℝ)^(0.8:ℝ) ∧
  ((univ.filter fun j => mean x.row (fun i => A i j) < x.lo-δ).card:ℝ) ≤ (n:ℝ)^(0.8:ℝ)

theorem hybridFull {δ : ℝ} {A : Fin n → Fin n → ℝ} {x : Answer n}
    (h : Hybrid δ univ univ A x) :
    sound A ⟨x.lo-δ,x.lo+δ,x.row,x.col⟩ :=
  ⟨fun j => h.2.2.1 j (mem_univ _),fun i => h.2.1 i (mem_univ _)⟩

#print axioms hybridFull
end
end Review

