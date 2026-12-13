import C5Rates

namespace Complexity
open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch
open BinaryReduction.WholeWindow MeasureTheory Bandit Filter Real RangeProof
noncomputable section
universe u
variable {n : ℕ} [NeZero n] {D : InputClass} {s Q : ℝ} {t : BinaryReduction.WholeWindow.Task}

/-- The same constants work simultaneously in both input classes, for
either requested strategy task, and for any two families between the
finite, pathwise construction and the unrestricted expected-cost model. -/
theorem separated {s0 : ℝ} (h0 : 0 < s0) (h1 : s0 < 1/2) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ P V, Between P → Between V → ∀ D D' t, (t = .gap ∨ t = .both) →
      ∀ s, 0<s → s≤s0 →
      c*log (1+RangeProof.D n s) ≤ optimum P n D t s / optimum V n D' .value s := by
  obtain ⟨c,hc,H⟩ := strategy_rate h0 h1
  refine ⟨c/3000003,by positivity,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with k hk hk1
  let : NeZero k := ⟨by omega⟩
  intro P V h v D D' t ht s hs hs1
  obtain ⟨lo,hi⟩ := estimate v hs (by linarith) D' k
  have bound := (hk P h D t ht s hs hs1).1
  have hlog : 0 ≤ log k := log_nonneg (by exact_mod_cast hk1)
  have d : 0 ≤ RangeProof.D k s := le_min (by positivity) (by positivity)
  have nz := np k
  rw [le_div_iff₀ (lt_of_lt_of_le (by positivity : 0 < (k:ℝ)/3) lo)]
  have pos : 0 ≤ c/3000003*log (1+RangeProof.D k s) :=
    mul_nonneg (by positivity) (log_nonneg (by linarith))
  apply (mul_le_mul_of_nonneg_left (hi.trans
    (mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num))) pos).trans
  apply le_trans _ bound
  unfold RangeProof.F
  exact le_of_eq (by ring)

theorem divergence {s0 : ℝ} (h0 : 0<s0) (h1 : s0<1/2) {σ : ℕ → ℝ}
    (good : ∀ᶠ n : ℕ in atTop, 0 < σ n ∧ σ n ≤ s0)
    (speed : Tendsto (fun n : ℕ => (n:ℝ)*(σ n)^2) atTop atTop)
    {P V : Family} (h : Between P) (v : Between V) (D D' : InputClass)
    (ht : t = .gap ∨ t = .both) :
    Tendsto (fun n => optimum P n D t (σ n) / optimum V n D' .value (σ n)) atTop atTop := by
  obtain ⟨c,hc,H⟩ := separated h0 h1
  have logs : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_atTop.2
  intro r
  filter_upwards [H,good,speed.eventually (eventually_ge_atTop (exp (r/c))),
    logs.eventually (eventually_ge_atTop (exp (r/c)))] with k hk bk a b
  obtain ⟨p,q⟩ := bk
  have f : exp (r/c) ≤ RangeProof.D k (σ k) := le_min a (by
    rw [le_div_iff₀ (by positivity : 0 < (σ k)^2)]
    exact (mul_le_of_le_one_right (exp_pos _).le (by nlinarith)).trans b)
  apply le_trans _ (hk P V h v D D' t ht _ p q)
  have g := log_le_log (exp_pos (r/c)) (le_trans f
    (show RangeProof.D k (σ k) ≤ 1+RangeProof.D k (σ k) by linarith))
  rw [log_exp] at g
  linarith [(div_le_iff₀ hc).mp g]

theorem fixed {s : ℝ} (hs : 0<s) (hs' : s<1/2) (D : InputClass)
    (ht : t = .gap ∨ t = .both) :
    Tendsto (fun n => optimum unrestricted n D t s /
      optimum unrestricted n D .value s) atTop atTop := by
  apply divergence (σ:=fun _ => s) hs hs' (Eventually.of_forall (fun _ => ⟨hs,le_rfl⟩)) _ standard standard D D ht
  apply tendsto_atTop.2
  intro r
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (r/s^2))] with k hk
  exact (div_le_iff₀ (by positivity : 0<s^2)).mp hk

#print axioms separated
#print axioms divergence
#print axioms fixed
end
end Complexity

