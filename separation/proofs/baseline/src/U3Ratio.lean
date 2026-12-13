import U3Unified
import C5Separation
namespace Thin
open Complexity RangeProof Filter Real BinaryReduction.WholeWindow
noncomputable section

/-- Uniform two-sided separation factors wherever the value estimate
also has a matching lower bound. The two cost models and input classes
may be selected independently. -/
theorem matched_ratio
    (hyp : ∀ {n M : ℕ} [NeZero n] {s : ℝ} (P : Param n M s),
      0<s → ∀ D, Exact n D s M (4096*n*P.p*M))
    {s0 α : ℝ} (h0 : 0<s0) (h1 : s0<1/2) (ha : α<1/2) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ P V, Between P → Between V →
      ∀ D D' t, (t = .gap ∨ t = .both) → ∀ s, (n:ℝ)^(-α) ≤ s → s≤s0 →
      c*log (1+RangeProof.D n s) ≤ optimum P n D t s / optimum V n D' .value s ∧
      optimum P n D t s / optimum V n D' .value s ≤ C*log (1+RangeProof.D n s) := by
  obtain ⟨c,hc,lower⟩ := separated h0 h1
  obtain ⟨v,hv,value⟩ := value_rate ha
  obtain ⟨_,_,upper⟩ := unified hyp h0 h1
  refine ⟨c,4000000000000000/v,hc,by positivity,?_⟩
  filter_upwards [lower,value,upper,eventually_ge_atTop (1:ℕ)] with n low val up hn
  let : NeZero n := ⟨by omega⟩
  intro P V hP hV D D' t ht s hs hs'
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have ps := (Real.rpow_pos_of_pos pn (-α)).trans_le hs
  refine ⟨low P V hP hV D D' t ht s ps hs',?_⟩
  have vs := (val V hV D' s hs (by linarith)).1
  have ss := (up P hP D t ht s ps hs').1.2
  have pv := lt_of_lt_of_le (by positivity) vs
  have logn : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  have d : 0 ≤ RangeProof.D n s := le_min (by positivity) (by positivity)
  have hl := log_nonneg (show 1≤1+RangeProof.D n s by linarith)
  rw [div_le_iff₀ pv]
  apply ss.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left vs (by positivity))
  unfold RangeProof.F
  exact le_of_eq (by field_simp)

theorem fixed_separation
    (hyp : ∀ {n M : ℕ} [NeZero n] {s : ℝ} (P : Param n M s),
      0<s → ∀ D, Exact n D s M (4096*n*P.p*M))
    {s : ℝ} (hs : 0<s) (hs' : s<1/2) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ P V, Between P → Between V →
      ∀ D D' t, (t = .gap ∨ t = .both) →
        c*log (log n) ≤ optimum P n D t s / optimum V n D' .value s ∧
        optimum P n D t s / optimum V n D' .value s ≤ C*log (log n) := by
  obtain ⟨c,hc,H⟩ := fixed_rate hyp hs hs'
  refine ⟨c*s^2/3000003,24000000000000000/s^2,by positivity,by positivity,?_⟩
  have lim : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [H,lim.eventually (eventually_ge_atTop 1),eventually_ge_atTop (1:ℕ)]
    with n h lg hn
  let : NeZero n := ⟨by omega⟩
  intro P V hP hV D D' t ht
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl := log_nonneg lg
  obtain ⟨lo,hi⟩ := Complexity.estimate hV hs (by linarith) D' n
  have pv := lt_of_lt_of_le (by positivity) lo
  obtain ⟨sl,su⟩ := (h P hP D t ht).1
  constructor
  · rw [le_div_iff₀ pv]
    apply (mul_le_mul_of_nonneg_left
      (hi.trans (mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num)))
      (by positivity)).trans
    apply le_trans _ sl
    exact le_of_eq (by field_simp)
  rw [div_le_iff₀ pv]
  apply su.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left lo (by positivity))
  exact le_of_eq (by ring)
#print axioms matched_ratio
#print axioms fixed_separation
end
end Thin