import W4Main
import W4Linear

namespace Thin
open Complexity RangeProof Filter Real BinaryReduction.WholeWindow
noncomputable section

theorem rate_maximum {n : ℕ} {s : ℝ} (hn : 2 ≤ n) (hs : 0<s) :
    RangeProof.F n s ≤ (n:ℝ)^2 := by
  have lg := log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast show 1≤n by omega)
  have d : 0 ≤ RangeProof.D n s := le_min (by positivity) (by positivity)
  have l := log_le_sub_one_of_pos (show 0 < 1+RangeProof.D n s by linarith)
  have k : log (1+RangeProof.D n s) ≤ n*s^2 := by
    have e : RangeProof.D n s ≤ n*s^2 := min_le_left _ _
    linarith
  exact (mul_le_mul_of_nonneg_left k (show 0 ≤ (n:ℝ)/s^2 by positivity)).trans_eq
    (by field_simp)

theorem each_lower {s0 : ℝ} (h0 : 0<s0) (h1 : s0<1/2) :
    ∃ c : ℝ, 0<c ∧ ∀ n : ℕ, ∀ [NeZero n], 2≤n → ∀ D t, (t = .gap ∨ t = .both) →
      ∀ s, 0<s → s≤s0 → ∀ Q, Admissible n D t s Q → c*RangeProof.F n s ≤ Q := by
  obtain ⟨c,hc,H⟩ := strategy_lower.{0} h0 h1
  obtain ⟨N,up⟩ := eventually_atTop.1 H
  refine ⟨min c (1/(6*((N:ℝ)+1))),by positivity,?_⟩
  intro n nz hn D t ht s hs hs' Q alg
  obtain ⟨Ω,u,μ,p,r⟩ := toColumn alg ht
  let := u
  let := p
  have nn : 0 ≤ RangeProof.F n s := le_trans (by positivity)
    (rate_minimum hn hs (by linarith))
  rcases le_total N n with j|j
  · exact (mul_le_mul_of_nonneg_right (min_le_left ..) nn).trans (up n j s hs hs' μ r)
  apply le_trans _ (column_linear (by linarith : s<1/2) r)
  apply (mul_le_mul (min_le_right ..) (rate_maximum hn hs) nn (by positivity)).trans
  have cmp : (n:ℝ) ≤ N := by exact_mod_cast j
  have two : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith

/-- Both asymptotic constants can be chosen to cover every dimension
starting at two, simultaneously in the input class and accuracy. -/
theorem all_dimensions {s0 : ℝ} (h0 : 0<s0) (h1 : s0<1/2) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ n : ℕ, ∀ [NeZero n], 2≤n → ∀ D s, 0<s → s≤s0 →
      (∀ P, Between P → ∀ t, (t = .gap ∨ t = .both) →
        c*(n*paperF n s) ≤ optimum P n D t s ∧
        optimum P n D t s ≤ min ((n:ℝ)^2) (C*(n*paperF n s))) ∧
      ∃ R : ℕ, Exact n D s R (min ((n:ℝ)^2) (C*(n*paperF n s))) ∧
        (R:ℝ) ≤ (10:ℝ)^10/s := by
  obtain ⟨c,hc,l⟩ := each_lower h0 h1
  obtain ⟨C,hC,u⟩ := batched_finite machine
  refine ⟨c,C,hc,hC,?_⟩
  intro n nz hn D s hs hs'
  rw [←notation_eq]
  obtain ⟨R,A,e⟩ := u n hn D s hs (by linarith)
  refine ⟨fun P h t ht => ?_,R,A,e⟩
  have b := l n hn D t ht s hs hs'
  exact ⟨opt_lower h hs b,opt_upper h ⟨_,b⟩ (A.forget ht)⟩

#print axioms rate_maximum
#print axioms each_lower
#print axioms all_dimensions
end
end Thin
