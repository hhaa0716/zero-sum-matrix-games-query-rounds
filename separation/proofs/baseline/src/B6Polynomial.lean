import B6Sharp

namespace Complexity
open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch
open BinaryReduction.WholeWindow MeasureTheory Bandit Filter Real RangeProof
noncomputable section
universe u
variable {n : ℕ} [NeZero n] {D : InputClass} {s Q : ℝ} {t : BinaryReduction.WholeWindow.Task}

omit [NeZero n] in
theorem compare {β : ℝ} (hb : 0<β) (hu : β≤1) (hn : (2:ℝ) ≤ n) (lg : 1≤log n)
    (hs : 0<s) (hs1 : s<1) (h : s≤(n:ℝ)^(-β)) :
    β*(n*Dcost n s) ≤ RangeProof.F n s := by
  have np : 0 < (n:ℝ) := by linarith
  have logL : log (1+n*s^2) ≤ 2*log n := by
    have e : 1+n*s^2 ≤ (n:ℝ)^2 := by
      nlinarith [mul_le_mul_of_nonneg_left (show s^2≤1 by nlinarith) np.le]
    have a := log_le_log (by positivity) e
    rw [log_pow] at a;push_cast at a;exact a
  have k : β*log (1+n*s^2) ≤ log (1+RangeProof.D n s) := by
    rcases min_choice (n*s^2) (log n / s^2) with a|a
    · unfold RangeProof.D
      rw [a];exact mul_le_of_le_one_left (log_nonneg (by nlinarith [show 0 ≤ n*s^2 by positivity])) hu
    · have v := log_le_log hs h
      rw [log_rpow np] at v
      have g : 0 < log n := by linarith
      have p := log_le_log (show 0 < log n/s^2 by positivity)
        (show log n/s^2 ≤ 1+RangeProof.D n s by unfold RangeProof.D;rw [a];linarith)
      rw [log_div g.ne' (by positivity),log_pow] at p;push_cast at p
      linarith [log_nonneg lg,mul_le_mul_of_nonneg_left logL hb.le]
  exact le_trans (le_of_eq (by unfold Dcost;ring))
    (mul_le_mul_of_nonneg_left k (show 0 ≤ (n:ℝ)/s^2 by positivity))

theorem polynomial {β : ℝ} (hb : 0<β) (hu : β≤1) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ P, Between P → ∀ D t,
      (t = .gap ∨ t = .both) → ∀ s, 0<s → s ≤ (n:ℝ)^(-β) →
      (c*RangeProof.F n s ≤ optimum P n D t s ∧
       optimum P n D t s ≤ 40000000000000/β*RangeProof.F n s) ∧
      ∃ R : ℕ, Exact n D s R (40000000000000/β*RangeProof.F n s) ∧
        (R:ℝ) ≤ 25600000*s^(-(2:ℝ)/3)*log n ∧ (R:ℝ) ≤ 25600000/s := by
  obtain ⟨c,hc,L⟩ := strategy_lower.{0} (s0:=1/4) (by norm_num) (by norm_num)
  have lg : Tendsto (fun m : ℕ => log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have lt : Tendsto (fun m : ℕ => (m:ℝ)^(-β)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hb).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨c,hc,?_⟩
  filter_upwards [L,appendixA hb,lg.eventually (eventually_ge_atTop 1),
    lt.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),eventually_ge_atTop (2:ℕ)]
    with m low up logm small m2
  intro nz P h D t ht s hs hs1
  have a : ∀ q, Admissible m D t s q → c*RangeProof.F m s ≤ q := by
    intro q alg
    obtain ⟨Ω,u,μ,p,r⟩ := toColumn alg ht
    let := u
    let := p
    exact low s hs (hs1.trans small.le) μ r
  obtain ⟨R,y,b,d⟩ := up D s hs hs1
  have cmp := Complexity.compare hb hu (by exact_mod_cast m2) logm hs (by linarith) hs1
  have size : 40000000000000*m*Dcost m s ≤ 40000000000000/β*RangeProof.F m s := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hb];linarith
  have Y := y.more size
  exact ⟨⟨opt_lower h hs a,opt_upper h ⟨_,a⟩ (Y.forget ht)⟩,R,Y,b,d⟩

#print axioms compare
#print axioms polynomial
end
end Complexity

