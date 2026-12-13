import R5Fit

namespace RoundBudget
open Real MeasureTheory Paper01 Paper01.FirstReadNormalForm BinaryReduction.WholeWindow
open scoped Classical
noncomputable section
variable {n R h L m : ℕ} {s p q a : ℝ} {D : InputClass} {task : Task}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem base_conditions (hn : 1200 ≤ log (n:ℝ))
    (hs : 2*log (log n)/log n ≤ s) :
    0 < s ∧ 1 ≤ s*log n ∧ (log n)^2 ≤ exp (s*log n) := by
  have p : 0 < log (n:ℝ) := by linarith
  have ell : 1 ≤ log (log (n:ℝ)) := (le_log_iff_exp_le p).mpr (by linarith [exp_one_lt_d9])
  have y := (div_le_iff₀ p).mp hs
  have e : 2 * log (log (n:ℝ)) = log ((log n)^2) := by rw [log_pow];norm_num
  refine ⟨lt_of_lt_of_le (div_pos (by linarith) p) hs,by linarith,?_⟩
  exact (log_le_iff_le_exp (by positivity)).mp (e.symm.le.trans y)

theorem small_scale (hn : 1200 ≤ log (n:ℝ)) (hs : 2*log (log n)/log n ≤ s)
    (hq : 1 ≤ q) (hh : 0<h) (hL : 0<L) (hf : 2*s*volume h L ≤ 1)
    (he : 4*max s (log q / log n) < 1/(L:ℝ)) :
    1200*volume h L*q ≤ root n h L := by
  obtain ⟨sp,sN,xN⟩ := base_conditions hn hs
  have p : 0 < log (n:ℝ) := by linarith
  have np : 0 < (n:ℝ) := by by_contra! e;have z := le_antisymm e (Nat.cast_nonneg n);rw [z,log_zero] at p;linarith
  let x := exp (max s (log q / log n)*log n)
  have v1 : 1 ≤ volume h L := (vol_bounds hh).1
  have vp : 0 < volume h L := by linarith
  have hx : log (n:ℝ) ≤ x := by
    refine le_trans (show log (n:ℝ) ≤ (log n)^2 by nlinarith) (xN.trans ?_)
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left ..) p.le)
  have hq' : q ≤ x := by
    apply (log_le_iff_le_exp (by linarith : 0<q)).mp
    exact (div_le_iff₀ p).mp (le_max_right ..)
  have v : volume h L ≤ x := by
    apply le_trans _ hx
    apply le_of_mul_le_mul_left _ sp
    linarith
  have f : 1200*volume h L*q*volume h L ≤ x^4 := by
    rw [show x^4=x*x*x*x by ring]
    have xp : 0 < x := by linarith
    gcongr
    linarith
  have g : x^4 ≤ (n:ℝ)^((L:ℝ)⁻¹) := by
    unfold x
    rw [←exp_nat_mul,Real.rpow_def_of_pos (by linarith : 0<(n:ℝ)),exp_le_exp]
    rw [one_div] at he
    push_cast
    linarith only [mul_le_mul_of_nonneg_right he.le p.le]
  have b : (L:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hL)
  have u : (n:ℝ)^((L:ℝ)⁻¹) ≤ root n h L*volume h L := by
    calc
      _ = ((n:ℝ)/volume h L*volume h L)^((L:ℝ)⁻¹) := by rw [div_mul_cancel₀ _ vp.ne']
      _ = root n h L * (volume h L)^((L:ℝ)⁻¹) := Real.mul_rpow (by positivity) vp.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa using rpow_le_rpow_of_exponent_le v1 b)
        (by unfold root;positivity)
  exact le_of_mul_le_mul_right (f.trans (g.trans u)) vp

theorem big_scale (hq : q ≤ (n:ℝ)*s^2/1000)
    (hh : 0<h) (hf : 2*s*volume h 1 ≤ 1) (sp : 0<s) :
    1200*volume h 1*q ≤ root n h 1 := by
  have vp : 0 < volume h 1 := zero_lt_one.trans_le (vol_bounds hh).1
  unfold root
  rw [Nat.cast_one,inv_one,Real.rpow_one,le_div_iff₀ vp]
  have b := pow_le_pow_left₀ (by positivity) hf 2
  have e := mul_le_mul_of_nonneg_right hq (sq_nonneg (volume h 1))
  linarith only [e,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) n),Nat.cast_nonneg (α:=ℝ) n]

#print axioms small_scale
#print axioms big_scale
end
end RoundBudget

