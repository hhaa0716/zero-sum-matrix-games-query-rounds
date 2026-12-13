import HybCompare
import CutMix

namespace Matched.Center
open Real Finset Posterior
noncomputable section

/-- Truncated hybrid inequality for arbitrary adaptive, nonrepeating binary tests.
No assumptions on the tails of the accumulated charge under either prior. -/
theorem weighted_hybrid {ι : Type} [Fintype ι] {n N L : ℕ} {t : DT n} {θ r H : ℝ}
    (b : ι → ℝ) (p q : Law ι) (ok : Ok ∅ N t) (scale : Scale θ r)
    (hH : 0 < H) (hf : (n:ℝ)*r^2 ≤ H) (hb : ∀ i, |b i| ≤ r/2)
    (mom : ∀ k ≤ L, p.E (fun i => b i ^ k) = q.E (fun i => b i ^ k)) :
    |priorPay b p θ (fun v => eval (weighted v H ∅ t)) -
     priorPay b q θ (fun v => eval (weighted v H ∅ t))| ≤
    n * (64*(1/2:ℝ)^L * exp (64*r^4*n*θ^2+1024*r^2*θ*(H+n*r^2)) + 2*(n*r^2/H)^4) := by
  refine weighted_chain (L := L) b p q ok scale hH hb ?_
  intro c hc h m h0 _ m0 mn
  exact cut_mix_n c b p q L scale.radius scale.short hc hH h0 m0 mn hf hb mom

#print axioms weighted_hybrid
end
end Matched.Center