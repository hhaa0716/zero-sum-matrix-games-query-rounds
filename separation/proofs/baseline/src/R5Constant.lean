import R5Lambda
import R5Order

namespace RoundBudget
open Real MeasureTheory Paper01 Paper01.FirstReadNormalForm BinaryReduction.WholeWindow
open scoped Classical
noncomputable section
variable {n R h L m : ℕ} {s p q a : ℝ} {D : InputClass} {task : Task}
open Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel Filter
variable {Q C : ℝ}

open Edge2.Coarse.Stair (logN diverges)
variable {j : ℕ} {s₀ c : ℝ}


theorem near_lower {ε : ℝ} (ep : 0<ε) :
    ∃ η : ℝ, 0<η ∧ ∀ (n : ℕ) [NeZero n] (D : InputClass) (t : Task) (s q : ℝ),
      1 < (n:ℝ) → 0<s → s≤η → inBand n s q →
      ∀ R, admits n D t s R (n*q) → 2-ε ≤ R*s := by
  obtain ⟨d,K,dp,k,g⟩ := sharp_lower ep
  have kp : 0<K := by linarith
  refine ⟨min d (1/K),by positivity,?_⟩
  intro n nz D t s q hn hs h a R alg
  obtain ⟨x,y⟩ := le_min_iff.mp h
  have l : K ≤ q := by
    have z : K ≤ 1/s := (le_div_iff₀ hs).mpr (by linarith [(le_div_iff₀ kp).mp y])
    have u : s ≤ 1 := y.trans ((div_le_iff₀ kp).mpr (by linarith))
    exact z.trans ((one_div_le_one_div_of_le (by positivity) (by nlinarith : s^2 ≤ s)).trans a.1)
  have e := g n D t s q hn hs l (by rw [max_eq_left a.2];exact x) R alg
  rwa [max_eq_left a.2] at e

/-- Uniform two-sided (2+o(1))/s over all sufficiently small s and all
s log n ≥ 3 log log n. The lower bound is for expected budgets.
The upper bound has a pathwise cap. -/
theorem diagonal_high (hC : 1≤C) {ε : ℝ} (ep : 0<ε) :
    ∃ η : ℝ, 0<η ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (D : InputClass) (t : Task) (s : ℝ),
      3*log (log n)/log n ≤ s → s ≤ η →
      let Q := n*highPrice C n s
      let r := minimum n D t s Q
      IsLeast {R | admits n D t s R Q} r ∧
      2-ε ≤ r*s ∧ (r:ℝ)*s ≤ 2+ε ∧
      ∃ R, Path n D t s R Q ∧ (R:ℝ)*s ≤ 2+ε := by
  obtain ⟨x,xp,lo⟩ := near_lower ep
  obtain ⟨y,yp,hi⟩ := sharp_upper ep
  have lim : Tendsto (fun n : ℕ => log (log (n:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨min x y,by positivity,?_⟩
  filter_upwards [hi,ready_event,lim.eventually (eventually_ge_atTop C)] with n g r cap
  intro nz D t s hs h
  have np : 1 < (n:ℝ) := by linarith [r.2.1]
  have sp : 0<s := lt_of_lt_of_le (div_pos (by linarith [r.2.2.1]) (log_pos np)) hs
  obtain ⟨a,b⟩ := le_min_iff.mp h
  obtain ⟨R,path,u⟩ := g D t s C hC sp b
  obtain ⟨least,leB⟩ := Unified.attain
    (M:=fun k => admits n D t s k (n*highPrice C n s)) path.model
  exact ⟨least,lo n D t s _ np sp a (high_cap r hs hC cap) _ least.1,
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr leB) sp.le).trans u,R,path,u⟩

#print axioms near_lower
#print axioms diagonal_high

end
end RoundBudget

