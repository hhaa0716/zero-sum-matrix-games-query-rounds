import C5Full

namespace Complexity
open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch
open BinaryReduction.WholeWindow MeasureTheory Bandit Filter Real RangeProof
noncomputable section
universe u
variable {n : ℕ} [NeZero n] {D : InputClass} {s Q : ℝ} {t : BinaryReduction.WholeWindow.Task}

variable {P : Family}

theorem linear (hs : s<1) (h : Admissible n D .value s Q) : (n:ℝ)/3 ≤ Q := by
  obtain ⟨Ω,m,μ,prob,alg⟩ := toValue h
  let := m
  let := prob
  exact Matched.linear hs alg

theorem estimate (h : Between P) (hs : 0<s) (h1 : s<1) (D : InputClass) (n : ℕ) [NeZero n] :
    (n:ℝ)/3 ≤ optimum P n D .value s ∧
    optimum P n D .value s ≤ 3000003*min ((n:ℝ)^2) (n/s^2) :=
  ⟨opt_lower h hs (fun _ => linear h1),
   opt_upper h ⟨_,fun _ => linear h1⟩ (value_upper D n hs h1)⟩

theorem value_rate {α : ℝ} (hα : α < 1/2) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ P, Between P → ∀ D s,
      (n:ℝ)^(-α) ≤ s → s<1 →
      c*(n/s^2) ≤ optimum P n D .value s ∧ optimum P n D .value s ≤ 3000003*(n/s^2) := by
  obtain ⟨c,hc,H⟩ := Matched.core.{0} hα
  refine ⟨c,hc,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with k hk hk1
  let : NeZero k := ⟨by omega⟩
  intro P h D s hs hs1
  have pos : 0<s := (Real.rpow_pos_of_pos (np k) (-α)).trans_le hs
  refine ⟨opt_lower h pos ?_,(estimate h pos hs1 D k).2.trans
    (mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num))⟩
  intro q alg
  obtain ⟨Ω,m,μ,p,a⟩ := toValue alg
  let := m
  let := p
  exact hk s hs hs1 μ a

theorem strategy_rate {s0 : ℝ} (h0 : 0<s0) (h1 : s0<1/2) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ P, Between P → ∀ D t, (t = .gap ∨ t = .both) →
      ∀ s, 0<s → s≤s0 →
      c*RangeProof.F n s ≤ optimum P n D t s ∧ optimum P n D t s ≤ (n:ℝ)^2 := by
  obtain ⟨c,hc,H⟩ := strategy_lower.{0} h0 h1
  refine ⟨c,hc,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with k hk hk1
  let : NeZero k := ⟨by omega⟩
  intro P h D t ht s hs hs1
  have b (q : ℝ) (alg : Admissible k D t s q) : c*RangeProof.F k s ≤ q := by
    obtain ⟨Ω,m,μ,p,a⟩ := toColumn alg ht
    let := m
    let := p
    exact hk s hs hs1 μ a
  exact ⟨opt_lower h hs b,opt_upper h ⟨_,b⟩ (complete D t hs)⟩

theorem quadratic (M : ℝ) (hM : 1 ≤ M) {s0 : ℝ} (h0 : 0<s0) (h1 : s0<1/2) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ P, Between P → ∀ D t, (t = .gap ∨ t = .both) →
      ∀ s, 0<s → s≤s0 → (n:ℝ)*s^2 ≤ M →
      c*(n:ℝ)^2 ≤ optimum P n D t s ∧ optimum P n D t s ≤ (n:ℝ)^2 := by
  obtain ⟨c,hc,H⟩ := strategy_rate h0 h1
  have logs : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have mp : 0<M := by linarith
  refine ⟨c/(2*M),by positivity,?_⟩
  filter_upwards [H,logs.eventually (eventually_ge_atTop 1)] with k hk hl
  intro P h D t ht s hs hs1 hm
  obtain ⟨b,u⟩ := hk P h D t ht s hs hs1
  refine ⟨le_trans ?_ b,u⟩
  have cmp := mul_le_mul_of_nonneg_left (sat hM hl hs (by linarith) hm) hc.le
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0<2*M)]
  linarith

#print axioms estimate
#print axioms value_rate
#print axioms strategy_rate
#print axioms quadratic
end
end Complexity

