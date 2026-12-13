import V9Span
import V9Weak
import C5Rates

namespace Complexity
open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch
open BinaryReduction.WholeWindow MeasureTheory Bandit Filter Real RangeProof
noncomputable section
universe u
variable {n : ℕ} [NeZero n] {D : InputClass} {s Q : ℝ} {t : BinaryReduction.WholeWindow.Task}

open Matched
set_option maxHeartbeats 700000 in
/-- A secondary consequence of the uncentered experiment. This proves
a polylogarithmic loss near the square-root threshold, with exponent 13. -/
theorem nearQuadratic (hn : 10 ≤ (n:ℝ)) (hl : 1 ≤ log n)
    (hs : s<1) (small : (n:ℝ)*s^2 ≤ 1) (alg : Admissible n D .value s Q) :
    (n:ℝ)^2/(10^55*(log n)^13) ≤ Q := by
  let l := log n
  have a : 1 ≤ l := hl
  have p : 0 < l := by linarith
  have hp := np n
  let x := √(10^20*l^5/(n:ℝ))
  have px : 0 < x := by unfold x;positivity
  have hx : (n:ℝ)*x^2 = 10^20*l^5 := by
    unfold x;rw [Real.sq_sqrt (by positivity)];field_simp
  have l5 := one_le_pow₀ a (n:=5)
  have l2 := one_le_pow₀ a (n:=2)
  have sx : s ≤ x := by nlinarith [show s^2 ≤ x^2 from
    le_of_mul_le_mul_left (by linarith) hp]
  obtain ⟨B,hb,bb,pr⟩ := narrow a
  have b2 := pow_le_pow_left₀ hb.le bb 2
  have b4 := pow_le_pow_left₀ hb.le bb 4
  have lp : l ≤ l^5 := by simpa using pow_le_pow_right₀ a (by decide : (1:ℕ)≤5)
  by_cases h : 16000000*l^2*x ≤ 1
  · have f1 : x≤1/2 := by nlinarith [mul_le_mul_of_nonneg_right l2 px.le]
    have f2 : 2*B*x ≤ 1/8 := by nlinarith [mul_le_mul_of_nonneg_right bb px.le]
    have f3 : 1280000*B^2*l ≤ n*x^2 := by
      linarith only [hx,mul_le_mul_of_nonneg_right b2 p.le,show 0 < l^5 by positivity]
    have f4 : 100*l < n*x^2 := by linarith
    have ee : (n:ℝ)^(1/l) = exp 1 := by
      rw [Real.rpow_def_of_pos hp,show log n*(1/l) = 1 by change l*(1/l)=1;field_simp]
    have f5 : 48*l ≤ (n:ℝ)*(1/(n:ℝ)^(1/l))*x^2 := by
      rw [ee,show (n:ℝ)*(1/exp 1)*x^2 = (n:ℝ)*x^2 / exp 1 by ring,le_div_iff₀ (exp_pos _)]
      linarith [mul_le_mul_of_nonneg_left exp_one_lt_d9.le p.le]
    obtain ⟨Ω,m,μ,prob,runA⟩ := toValue alg
    let := m
    let := prob
    apply le_trans _ (smallError sx hb pr hn hl px f1 f2 f3 f4 f5 runA)
    change (n:ℝ)^2/(10^55*l^13) ≤ _
    field_simp
    linarith only [mul_le_mul_of_nonneg_right b4 (show 0 ≤ (n:ℝ)*x^2 by positivity),
      congrArg (fun y : ℝ => l^8*y) hx,show 0 ≤ l^13 by positivity]
  · apply le_trans _ (Complexity.linear hs alg)
    have hh : 1 ≤ (16000000*l^2*x)^2 := one_le_pow₀ (le_of_not_ge h)
    have l9 : l^9 ≤ l^13 := pow_le_pow_right₀ a (by norm_num)
    have z : (n:ℝ) ≤ 10^54*l^13 := by
      linarith only [l9,mul_le_mul_of_nonneg_left hh hp.le,
        congrArg (fun y : ℝ => l^4*y) hx,show 0 ≤ l^13 by positivity]
    change (n:ℝ)^2/(10^55*l^13) ≤ _
    field_simp
    linarith only [z,show 0 ≤ l^13 by positivity]

theorem nearOpt {P : Family} (h : Between P) (hn : 10 ≤ (n:ℝ)) (hl : 1 ≤ log n)
    (hs : 0<s) (hu : s<1) (small : (n:ℝ)*s^2 ≤ 1) :
    (n:ℝ)^2/(10^55*(log n)^13) ≤ optimum P n D .value s :=
  opt_lower h hs (fun _ => nearQuadratic hn hl hu small)

#print axioms nearQuadratic
#print axioms nearOpt
end
end Complexity

