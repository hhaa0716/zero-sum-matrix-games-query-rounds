import Edge2Boundary
import Edge2StairRates

namespace Edge2.Coarse.Stair.Boundary
open Real MeasureTheory Filter RangeProof Complexity
open BinaryReduction.WholeWindow
noncomputable section

theorem optimum_lower (L : ℕ) (hL : 2 ≤ L) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ P, Between P → ∀ D t,
      (t = .gap ∨ t = .both) → ∀ x : ℝ, 0<x → x ≤ 1-1/(L:ℝ) →
      c*n*√(logN L n/logN (L+1) n) ≤ optimum P n D t x := by
  obtain ⟨c,hc,H⟩ := lower.{0} L hL
  refine ⟨c,hc,?_⟩
  filter_upwards [H,eventually_ge_atTop 1] with n hn hn1
  let : NeZero n := ⟨by omega⟩
  intro P good D t ht x hx hx'
  apply opt_lower good hx
  intro q alg
  obtain ⟨Ω,m,μ,prob,a⟩ := toColumn alg ht
  let := m
  let := prob
  exact hn x hx' μ a

theorem critical (L : ℕ) (hL : 2 ≤ L) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ P, Between P → ∀ D t,
      (t = .gap ∨ t = .both) →
      c*n*√(logN L n/logN (L+1) n) ≤ optimum P n D t (1-1/(L:ℝ)) := by
  obtain ⟨c,hc,H⟩ := optimum_lower L hL
  have le : 2 ≤ (L:ℝ) := by exact_mod_cast hL
  have pos : 0 < 1-1/(L:ℝ) := sub_pos.mpr ((div_lt_iff₀ (by linarith)).mpr (by linarith))
  exact ⟨c,hc,H.mono fun n h P hp D t ht => h P hp D t ht _ pos le_rfl⟩

#print axioms critical
#print axioms optimum_lower
end
end Edge2.Coarse.Stair.Boundary