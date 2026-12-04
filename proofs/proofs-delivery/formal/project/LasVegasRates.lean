import GroupedUniformRates

/-! Reducing the grouped solver's per-event allowance by (2n)⁻³ costs
at most a factor seven in its original integer query budget. -/
namespace Paper01.Upper.LasVegasRates
open Finset Paper01.DrawCounts GroupedParameters StageBudget
noncomputable section

private theorem ceil_seven {x y : ℝ} (h : x ≤ 7*y) : ⌈x⌉₊ ≤ 7*⌈y⌉₊ := by
  apply Nat.ceil_le.mpr
  push_cast
  exact h.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num))

private theorem entropy {n : ℕ} (hn : 1<n) {ξ A : ℝ} (hξ : 0<ξ) (hξ1 : ξ ≤ 1)
    (hA : Real.log n ≤ A) :
    A - Real.log (ξ*(1/(2*(n:ℝ))^3)) ≤ 7*(A-Real.log ξ) := by
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n:ℝ) := by linarith
  have hz : (2*(n:ℝ))^3 ≠ 0 := by positivity
  have logs : Real.log 2 ≤ Real.log (n:ℝ) := Real.log_le_log (by norm_num) h2
  have hx := Real.log_nonpos hξ.le hξ1
  rw [Real.log_mul hξ.ne' (one_div_ne_zero hz),Real.log_div one_ne_zero hz,
     Real.log_one,Real.log_pow,Real.log_mul (by norm_num) hn'.ne']
  norm_num
  linarith

theorem stage_cost {n : ℕ} (hn : 1<n) {a ξ : ℝ} (ha : 0<a) (hξ : 0<ξ)
    (hξ1 : ξ ≤ 1) (j : ℕ) :
    DenseSchedule.queryStage n (H a) a (κ a) (ξ*(1/(2*(n:ℝ))^3)) j ≤
      7 * DenseSchedule.queryStage n (H a) a (κ a) ξ j := by
  let e := tolerance j
  let d := delta a e
  let u := η n a e
  let D := (2:ℝ)^clippingExponent n a
  let K := netSize n d
  let z := 1/(2*(n:ℝ))^3
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have he : 0<e := div_pos (width_pos j) (by norm_num)
  have hd : 0<d := delta_pos he
  have hu : 0<u := eta_pos (by omega) ha he
  have hK : (1:ℝ) ≤ K := by exact_mod_cast (netSize_pos (by omega : 0<n) hd)
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hlog2 : Real.log n ≤ Real.log (2*(n:ℝ)) := Real.log_le_log (by linarith) (by linarith)
  have hlog3 : 0 ≤ Real.log (2*(n:ℝ)+1) := Real.log_nonneg (by linarith)
  have hc : columnDraws n K D d (ξ*z) ≤ 7*columnDraws n K D d ξ := by
    apply ceil_seven
    have hh := entropy hn hξ hξ1 (show Real.log n ≤ K*Real.log (2*(n:ℝ)+1) + Real.log n by
      linarith [mul_nonneg (show 0≤(K:ℝ) by positivity) hlog3])
    have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*D/d by dsimp [D]; positivity)
    nlinarith only [hh']
  have hr : rowDraws n K u (ξ*z) ≤ 7*rowDraws n K u ξ := by
    apply ceil_seven
    have hh := entropy hn hξ hξ1 (le_mul_of_one_le_left hlog hK)
    have hh' := div_le_div_of_nonneg_right hh hu.le
    simpa only [mul_div_assoc] using hh'
  have hm : empiricalDraws n d (ξ*z) ≤ 7*empiricalDraws n d ξ := by
    apply ceil_seven
    have hh := entropy hn hξ hξ1 hlog2
    have hh' := mul_le_mul_of_nonneg_left hh (sq_nonneg d⁻¹)
    nlinarith only [hh']
  change n*steps a e*(columnDraws n K D d (ξ*z)+H a*rowDraws n K u (ξ*z)+2*empiricalDraws n d (ξ*z))
    ≤ 7*(n*steps a e*(columnDraws n K D d ξ + H a*rowDraws n K u ξ + 2*empiricalDraws n d ξ))
  calc
    _ ≤ n*steps a e*(7*columnDraws n K D d ξ+H a*(7*rowDraws n K u ξ)+2*(7*empiricalDraws n d ξ)) :=
      Nat.mul_le_mul_left _ (add_le_add (add_le_add hc (Nat.mul_le_mul_left _ hr)) (Nat.mul_le_mul_left _ hm))
    _ = _ := by ring

theorem total_cost {n : ℕ} (hn : 1<n) {a e : ℝ} (ha : 0<a) (ha1 : a<1) (he : 0<e) (he1 : e<1) :
    (∑ j ∈ range (stages e he), (DenseSchedule.queryStage n (H a) a (κ a)
      (allowance a e*(1/(2*(n:ℝ))^3)) j : ℝ)) ≤
      7 * (DenseSchedule.queryCoefficient (H a) (κ a) * (n:ℝ)^(1+a) * e^(-(7/2:ℝ)) *
        (Real.log (2*(n:ℝ)/e))^2) := by
  obtain ⟨hξ,hξ1⟩ := allowance_range a he he1
  calc
    _ ≤ ∑ j ∈ range (stages e he), 7*(DenseSchedule.queryStage n (H a) a (κ a) (allowance a e) j:ℝ) := by
      apply sum_le_sum
      intro j _
      exact_mod_cast stage_cost hn ha hξ hξ1.le j
    _ = 7*∑ j ∈ range (stages e he), (DenseSchedule.queryStage n (H a) a (κ a) (allowance a e) j:ℝ) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (DenseSchedule.grouped_query_budget n (H a) (by omega) ha.le ha1.le
      (kappa_pos ha).le he he1) (by norm_num)

#print axioms stage_cost
#print axioms total_cost
end
end Paper01.Upper.LasVegasRates
