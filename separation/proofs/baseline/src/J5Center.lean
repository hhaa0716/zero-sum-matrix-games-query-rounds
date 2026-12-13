import J5Uniform
import C5Rates
namespace Complexity
open Matched.Center Filter Real
noncomputable section

theorem centered_value :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ P, Between P → ∀ D s, 0<s → s<1 →
      c*(min ((n:ℝ)^2) (n/s^2)*(log (2+n*s^2)/log n)^7) ≤
        optimum P n D .value s := by
  refine ⟨1/10^66,by positivity,?_⟩
  filter_upwards [largeN,eventually_ge_atTop (1:ℕ)] with n h hn
  let : NeZero n := ⟨by omega⟩
  intro P hp D s hs hs1
  refine opt_lower hp hs ?_
  intro q alg
  obtain ⟨Ω,m,μ,p,a⟩ := toValue alg
  let := m
  let := p
  exact uniform h.1 h.2.1 h.2.2 hs hs1 a

#print axioms centered_value
end
end Complexity