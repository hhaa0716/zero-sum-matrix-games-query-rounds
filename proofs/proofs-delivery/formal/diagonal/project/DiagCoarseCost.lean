import CrossAsymptotic
import Mathlib.Tactic

namespace Paper01.DiagCoarseCost
open Filter Real BinaryReduction.CrossParameters
noncomputable section

/-- The preliminary interval solver also fits the target uniform budget. -/
theorem bounds {n : ℕ} (hn : 4 ≤ n) (hx : 1 ≤ Real.log (n:ℝ))
    (hl : 1 ≤ Real.log (Real.log (n:ℝ))) :
    (Q n (1 / Real.sqrt (Real.log n)) : ℝ) ≤
        120000*(n:ℝ)*(Real.log n)^7 ∧
    (rounds (1 / Real.sqrt (Real.log n)) : ℝ) ≤
        7 * (Real.log n) / Real.sqrt (Real.log (Real.log n)) := by
  let x := Real.log (n:ℝ)
  have hx' : 1 ≤ x := hx
  have hxpos : 0 < x := by linarith
  have hypos : 0 < Real.sqrt x := Real.sqrt_pos.2 hxpos
  have hy1 : 1 ≤ Real.sqrt x := by simpa using (Real.sqrt_le_sqrt hx')
  have hyx : Real.sqrt x ≤ x := by nlinarith [Real.sq_sqrt hxpos.le]
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hs : 0 < 1 / Real.sqrt x := by positivity
  have hs1 : 1 / Real.sqrt x ≤ 1 := (div_le_iff₀ hypos).2 (by linarith)
  have hlog : Real.log (2*(n:ℝ)) ≤ 2*x := by
    rw [Real.log_mul (by norm_num) hnpos.ne']
    have h := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤n by exact_mod_cast (show 2≤n by omega))
    dsimp [x]; linarith
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have hlogpos : 0 ≤ Real.log (2*(n:ℝ)) := Real.log_nonneg (by linarith)
  constructor
  · have h := query_bound n (by omega) _ hs hs1
    calc
      (Q n (1/Real.sqrt x) : ℝ) ≤ _ := h
      _ = 30000*n*(Real.log (2*(n:ℝ)))^2*(Real.sqrt x)^5 := by field_simp
      _ ≤ 30000*n*(2*x)^2*x^5 := by gcongr
      _ = 120000*n*x^7 := by ring
  · rw [rounds_eq]
    push_cast
    rw [one_div_one_div]
    have hr := (Nat.ceil_lt_add_one hypos.le).le
    have hll : 0 < Real.log x := by change 1 ≤ Real.log x at hl; linarith
    have hsll : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.2 hll
    have hlx : Real.sqrt (Real.log x) ≤ Real.sqrt x :=
      Real.sqrt_le_sqrt (Real.log_le_self hxpos.le)
    apply (le_div_iff₀ hsll).2
    calc
      _ ≤ (7*Real.sqrt x)*Real.sqrt x := by gcongr; linarith
      _ = 7*x := by nlinarith [Real.sq_sqrt hxpos.le]

end
end Paper01.DiagCoarseCost
