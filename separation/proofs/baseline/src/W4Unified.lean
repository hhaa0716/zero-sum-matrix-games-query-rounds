import W4Choice
import B6Polynomial

namespace Thin
open Complexity RangeProof Filter Real BinaryReduction.WholeWindow
noncomputable section

/-- The branch for polynomially small s uses the finer bound on the number
of blocks from Appendix A. For larger s, the choice of block length here
bounds the number of batches directly. Both guarantees are per path. -/
theorem batched_pathwise
    (hyp : ∀ {n M : ℕ} [NeZero n] {s : ℝ} (P : Param n M s) (U : BlockParam P),
      0<s → ∀ D, Exact n D s (3*⌈(M:ℝ)/U.B⌉₊) (4*charge P)) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D s, 0<s → s<1 →
      ∃ R : ℕ, Exact n D s R ((10:ℝ)^17 * RangeProof.F n s) ∧ (R:ℝ) ≤ (10:ℝ)^10/s := by
  obtain ⟨_,_,small⟩ := polynomial (β:=1/1000) (by norm_num) (by norm_num)
  filter_upwards [small,block_choice,eventually_ge_atTop (1:ℕ)] with n sm large hn
  intro nz D s hs hs'
  rcases le_total s ((n:ℝ)^(-(1:ℝ)/1000)) with l|l
  · rw [show -(1:ℝ)/1000 = -(1/1000) by ring] at l
    obtain ⟨R,y,_,r⟩ := (sm unrestricted standard D .both (Or.inr rfl) s hs l).2
    have lg : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
    have d : 0 ≤ RangeProof.D n s := le_min (by positivity) (by positivity)
    have e : 0 ≤ RangeProof.F n s := mul_nonneg (by positivity) (log_nonneg (by linarith))
    exact ⟨R,y.more (mul_le_mul_of_nonneg_right (by norm_num) e),
      r.trans (div_le_div_of_nonneg_right (by norm_num) hs.le)⟩
  obtain ⟨M,P,U,cost,rnds⟩ := large s hs hs' l
  refine ⟨_,(hyp P U hs D).more cost,?_⟩
  push_cast
  exact rnds

theorem batched
    (hyp : ∀ {n M : ℕ} [NeZero n] {s : ℝ} (P : Param n M s) (U : BlockParam P),
      0<s → ∀ D, Exact n D s (3*⌈(M:ℝ)/U.B⌉₊) (4*charge P))
    {s0 : ℝ} (h0 : 0<s0) (h1 : s0<1/2) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ P, Between P → ∀ D t,
      (t = .gap ∨ t = .both) → ∀ s, 0<s → s≤s0 →
      (c*RangeProof.F n s ≤ optimum P n D t s ∧
       optimum P n D t s ≤ (10:ℝ)^17 * RangeProof.F n s) ∧
      ∃ R : ℕ, Exact n D s R ((10:ℝ)^17 * RangeProof.F n s) ∧ (R:ℝ) ≤ (10:ℝ)^10/s := by
  obtain ⟨c,hc,lo⟩ := strategy_lower.{0} h0 h1
  refine ⟨c,hc,?_⟩
  filter_upwards [lo,batched_pathwise hyp] with n low full
  intro nz P h D t ht s hs hs1
  have a : ∀ q, Admissible n D t s q → c*RangeProof.F n s ≤ q := by
    intro q alg
    obtain ⟨Ω,u,μ,p,r⟩ := toColumn alg ht
    let := u
    let := p
    exact low s hs hs1 μ r
  obtain ⟨R,y,r⟩ := full D s hs (by linarith)
  exact ⟨⟨opt_lower h hs a,opt_upper h ⟨_,a⟩ (y.forget ht)⟩,R,y,r⟩
#print axioms batched_pathwise
#print axioms batched
end
end Thin