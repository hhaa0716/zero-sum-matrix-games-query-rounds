import GapTierCost

namespace Paper01.GapTierCost
noncomputable section

/-- These constants fit the error allocated to the unknown matrix cells in a
single threshold comparison at tolerance `e = 1/(4*x)`. -/
theorem unknown_payoff {x a : ℝ} (hx : 0<x) (ha : 0<a) :
    4*((Real.sqrt a/32)/a)*((Real.sqrt a/32)/(x/10)) ≤ (1/(4*x))/4 := by
  have h : 4*((Real.sqrt a/32)/a)*((Real.sqrt a/32)/(x/10)) = 5/(128*x) := by
    field_simp
    nlinarith only [Real.sq_sqrt ha.le]
  rw [h]; field_simp; norm_num

/-- The entropy threshold paid at every violated layer is independent
of which layer is violated. -/
theorem heavy_cost {t B h : ℝ} (ht : 2≤t) (hb : 0≤B) (hh : B/t < h) :
    B/2 < (t-1)*h := by
  have ht' : 0<t := by linarith
  have hh' := (div_lt_iff₀ ht').mp hh
  have hp : 0<h := lt_of_le_of_lt (by positivity) hh
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) hp.le]

#print axioms unknown_payoff
#print axioms heavy_cost
end
end Paper01.GapTierCost
