import HybTree

namespace Matched.Center
open Real Finset Posterior
noncomputable section

/-- Sum the one-row comparison under the sequence of mixed product priors.
The test may depend on the prior sample through the terminal cutoff. -/
theorem weighted_chain {ι : Type} [Fintype ι] {n N L : ℕ} {t : DT n} {θ r H : ℝ}
    (b : ι → ℝ) (p q : Law ι) (ok : Ok ∅ N t) (scale : Scale θ r)
    (hH : 0 < H) (hb : ∀ i, |b i| ≤ r/2)
    (cancel : Node.LeafCancel n L b p q r H) :
    |priorPay b p θ (fun v => eval (weighted v H ∅ t)) -
     priorPay b q θ (fun v => eval (weighted v H ∅ t))| ≤
    n * (64*(1/2:ℝ)^L * exp (64*r^4*n*θ^2+1024*r^2*θ*(H+n*r^2)) + 2*(n*r^2/H)^4) := by
  refine prior_chain b p q (fun v => eval (weighted v H ∅ t)) (r:=r)
    (fun k => (hb k).trans (by linarith [scale.radius])) ?_
  intro i v hv
  have a := Node.estimate_weighted ok (init n i) scale hv hH b p q hb cancel
  unfold Node.testW Node.bankW at a
  simp only [root, charge, sum_empty, Node.bank_origin, Node.avgMass_origin] at a
  refine a.trans_eq ?_
  rw [exp_add (64*r^4*n*θ^2)]
  ring

#print axioms weighted_chain
end
end Matched.Center