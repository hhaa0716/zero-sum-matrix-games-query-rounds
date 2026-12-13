import B6End
import E3Public
import Edge2AdviceExact

namespace Complexity
open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch
open BinaryReduction.WholeWindow MeasureTheory Bandit Filter Real RangeProof
noncomputable section
universe u
variable {n : ℕ} [NeZero n] {D : InputClass} {s Q : ℝ} {t : BinaryReduction.WholeWindow.Task}

theorem sameScale {n : ℕ} (hn : 1 ≤ log n) (hs : 0<s) (h : s ≤ (n:ℝ)^(-(1:ℝ)/4)) :
    RangeProof.F n s = n*Dcost n s := by
  have p : 0<(n:ℝ) := by
    by_contra! e
    have a : (n:ℝ)=0 := le_antisymm e (by positivity)
    rw [a,log_zero] at hn;norm_num at hn
  have t := pow_le_pow_left₀ hs.le h 4
  rw [← Real.rpow_mul_natCast p.le,show (-(1:ℝ)/4)*(↑(4:ℕ):ℝ) = -1 by norm_num,
    Real.rpow_neg_one] at t
  have x : (n:ℝ)*s^2 ≤ log n / s^2 := by
    rw [le_div_iff₀ (by positivity : 0<s^2)]
    nlinarith only [hn,mul_le_mul_of_nonneg_left t p.le,mul_inv_cancel₀ p.ne']
  rw [RangeProof.F,RangeProof.D,min_eq_left x,Dcost]
  ring

theorem sharp :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ P, Between P → ∀ D t,
      (t = .gap ∨ t = .both) → ∀ s, 0<s → s ≤ (n:ℝ)^(-(1:ℝ)/4) →
      (c*RangeProof.F n s ≤ optimum P n D t s ∧
       optimum P n D t s ≤ 40000000000000*RangeProof.F n s) ∧
      ∃ R : ℕ, Exact n D s R (40000000000000*RangeProof.F n s) ∧
        (R:ℝ) ≤ 25600000*s^(-(2:ℝ)/3)*log n ∧ (R:ℝ) ≤ 25600000/s := by
  obtain ⟨c,hc,L⟩ := strategy_lower.{0} (s0:=1/4) (by norm_num) (by norm_num)
  have lg : Tendsto (fun m : ℕ => log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have lt : Tendsto (fun m : ℕ => (m:ℝ)^(-(1:ℝ)/4)) atTop (nhds 0) := by
    simpa only [Function.comp_def,neg_div] using (tendsto_rpow_neg_atTop (by norm_num : 0 < (1:ℝ)/4)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨c,hc,?_⟩
  filter_upwards [L,appendixA (by norm_num : 0 < (1:ℝ)/4),
    lg.eventually (eventually_ge_atTop 1),lt.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))]
    with m low up logm small
  intro nz P h D t ht s hs hs1
  have a : ∀ q, Admissible m D t s q → c*RangeProof.F m s ≤ q := by
    intro q alg
    obtain ⟨Ω,u,μ,p,r⟩ := toColumn alg ht
    let := u
    let := p
    exact low s hs (hs1.trans small.le) μ r
  obtain ⟨R,y,b,d⟩ := up D s hs (by rw [neg_div] at hs1; exact hs1)
  rw [mul_assoc,← sameScale logm hs hs1] at y
  exact ⟨⟨opt_lower h hs a,opt_upper h ⟨_,a⟩ (y.forget ht)⟩,R,y,b,d⟩

open Edge2.Advice in
theorem public_ae {K H : ℕ} {s0 : ℝ} (hk : 0 < K) (he : K=2*H)
    (hs0 : 0<s0) (hu : 1/(K:ℝ)+s0 < 1/2) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ h : K≤n, ∀ s : ℝ, 0<s → s≤s0 →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {Q : ℝ},
      Almost (Promised (Edge2.Advice.standard hk h)) μ s Q → c*RangeProof.F n s ≤ Q := by
  obtain ⟨c,hc,H⟩ := given_value.{u} hk he hs0 hu
  refine ⟨c,hc,?_⟩
  filter_upwards [H] with m hm
  intro h x hx hx1 Ω u μ p q alg
  exact hm h x hx hx1 μ (toSolver alg)

#print axioms sameScale
#print axioms sharp
#print axioms public_ae
end
end Complexity

