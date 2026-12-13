import Edge2StairDepth

namespace Edge2.Coarse.Stair.Boundary
open Real Filter
noncomputable section

theorem capacity {x a : ℝ} (ha : 1 ≤ a) (h : 16*a ≤ x) :
    ∃ t : ℕ, 0<t ∧ x ≤ 16*a*t ∧ 8*a*t ≤ x := by
  have hp : 0 < a := by linarith
  have hi : 4 ≤ x/(4*a) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨t,ht,l,u⟩ := floorHalf hi
  rw [div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)] at l
  rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)] at u
  exact ⟨t,ht,by linarith,by linarith⟩

theorem sizes (j : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ (r : Rates) (d : ℕ),
    OK r → tension r ≤ 6*log (logN j x) →
    1024*d*log (logN j x) ≤ logN j x*r.p →
    ∃ D : ℕ, 8*d ≤ D ∧ (D:ℝ)*tension r ≤ x/4 ∧ Plan r d D (j+1) 1 := by
  induction j with
  | zero =>
    filter_upwards [tendsto_log_atTop.eventually (growth 1 (by norm_num)),
      eventually_ge_atTop (1:ℝ)] with x up hx
    intro r d hr ht hd
    rw [logN] at ht hd
    have hp : 0 < x := by linarith
    have big := up.2.2
    have ex : exp (log x/2) * exp (log x/2) = x := by
      rw [← exp_add,add_halves,exp_log hp]
    have H : 16*tension r ≤ x := by nlinarith [up.1]
    obtain ⟨t,pos,g1,g2⟩ := capacity (tensionGe r) H
    have a := tensionGe r
    have l : 8*(d:ℝ) ≤ t*r.p := by
      apply (mul_le_mul_iff_right₀ (show 0 < log x by linarith [up.1])).mp
      have p0 := hr.hp.1
      linarith only [hd,mul_le_mul_of_nonneg_right g1 p0.le,
        mul_le_mul_of_nonneg_right ht (show 0 ≤ (t:ℝ)*r.p by positivity),
        show 0 ≤ (t:ℝ)*r.p*log x from mul_nonneg (by positivity) (by linarith [up.1])]
    have e : 8*d ≤ t := by
      exact_mod_cast l.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hr.hp.2.le)
    refine ⟨1+t,by omega,by push_cast;linarith,?_⟩
    exact .more pos (by simpa using l) (.done le_rfl)
  | succ j ih =>
    filter_upwards [tendsto_log_atTop.eventually ih,
      tendsto_log_atTop.eventually (growth 1 (by norm_num)),
      eventually_ge_atTop (1:ℝ),
      (diverges (j+1)).eventually (eventually_ge_atTop 2000)]
      with x small up hx _
    intro r d hr ht hd
    obtain ⟨D,hD,g,pl⟩ := small r d hr ht hd
    have a := tensionGe r
    have ah : 0 < tension r := by linarith
    have pos : 0 < x := by linarith
    have g0 : (D:ℝ) ≤ log x/4 :=
      (le_mul_of_one_le_right (Nat.cast_nonneg D) a).trans g
    have hl := log_le_sub_one_of_pos pos
    have big := up.2.2
    have ex : exp (log x/2) * exp (log x/2) = x := by
      rw [← exp_add,add_halves,exp_log pos]
    have ht' : tension r ≤ log x/4 :=
      (le_mul_of_one_le_left ah.le (show 1 ≤ (D:ℝ) by exact_mod_cast pl.le)).trans g
    have H : 16*tension r ≤ x := by nlinarith [up.1]
    obtain ⟨t,pt,g1,g2⟩ := capacity a H
    have logp : |log r.p| ≤ tension r := by
      unfold tension
      linarith [abs_nonneg (log (drift r)),abs_nonneg (log (decay r))]
    have e := (powSafe hr.hp.1 logp (show (D:ℝ)*tension r ≤ log x/2 by linarith [up.1])).1
    have high := mul_le_mul g1 e (exp_pos _).le (by positivity)
    rw [show x*exp (-(log x/2)) = exp (log x/2) by
      conv_lhs => lhs;rw [← exp_log pos]
      rw [← exp_add];congr 1;ring] at high
    have need : 8*(d:ℝ) ≤ t*r.p^D := by
      apply (mul_le_mul_iff_right₀ ah).mp
      have cmp : 8*(d:ℝ) ≤ D := by exact_mod_cast hD
      linarith only [mul_le_mul_of_nonneg_right cmp ah.le,g,big,high,up.1]
    exact ⟨D+t,by omega,by push_cast;nlinarith [up.1],append hr pl pt need⟩

#print axioms sizes
end
end Edge2.Coarse.Stair.Boundary