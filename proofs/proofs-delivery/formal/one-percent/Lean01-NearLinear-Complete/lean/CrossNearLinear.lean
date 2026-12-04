import CrossAsymptotic
import NearPolylog

/-! The explicit query bound satisfies the near-linear budget predicate used
verbatim by the lower bound in paper 01, for every fixed positive precision. -/
namespace BinaryReduction.CrossParameters

open Filter

theorem nearlinear_budget (s : ℝ) (hs : 0<s) (hs1 : s≤1) :
    Paper01.NearModel.NearLinear (fun n => (Q n s : ℝ)) := by
  apply Paper01.NearPolylog.polylog_nearlinear _ 2 (C := 30000/s^5) (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  calc
    (Q n s : ℝ) ≤ 30000*n*Real.log (2*(n:ℝ))^2/s^5 := query_bound n hn s hs hs1
    _ = 30000/s^5*n*Real.log (2*(n:ℝ))^2 := by ring

#print axioms nearlinear_budget
end BinaryReduction.CrossParameters
