import V2Distribution
namespace Matched.Center
open Finset Real
noncomputable section

structure Prior (ι : Type) [Fintype ι] (L : ℕ) (s r θ x : ℝ) where
  b : ι → ℝ
  weak : Law ι
  strong : Law ι
  bound : ∀ i, |b i| ≤ r/2
  matched : ∀ k ≤ L, weak.E (fun i => b i ^ k) = strong.E (fun i => b i ^ k)
  heavy : θ ≤ strong.E (fun i => flag (b i = 0))
  leakage : weak.E (fun i => (max (b i + 8*s) 0)^2) ≤ 4*s^2/x^4
  second : ∀ p : Law ι, p = weak ∨ p = strong → p.E (fun i => b i^2) ≤ 10^4*s^2
  tail2 : ∀ p : Law ι, p = weak ∨ p = strong →
    p.E (fun i => if 16*s < |b i| then b i^2 else 0) ≤ s^2/x^4
  tail4 : ∀ p : Law ι, p = weak ∨ p = strong →
    p.E (fun i => if 16*s < |b i| then b i^4 else 0) ≤ s^4/x^4

end
end Matched.Center
