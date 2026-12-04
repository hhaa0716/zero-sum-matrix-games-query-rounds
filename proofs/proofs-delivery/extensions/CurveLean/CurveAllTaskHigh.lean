import CurveAllTaskLower
import CurveHighParameters

/-! The one-letter case in the high-budget branch of F.7. The paid cells and
the batch cap use the same native payoff-query model as the finite witness. -/
namespace Paper01.CurveAllTaskHigh
open Filter MeasureTheory BinaryReduction.WholeWindow
universe u

theorem finite_cost {n R : ℕ} [NeZero n] {x : ℝ}
    (hx : 64 ≤ x) (hn : 4*x^2 ≤ (n:ℝ)) (fast : (R:ℝ) ≤ Real.sqrt x/8)
    (D : InputClass) (t : Task) {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (q : ℝ)
    (run : HasAlgorithm (n:=n) μ D t (1/x) R q) :
    ((n:ℝ)/x)^2 / 288 ≤ q := by
  obtain ⟨h,m,hh,hm,radix,large,depth,sep,fit⟩ := CurveHighParameters.choose n x hx hn
  have hx0 : 0 < x := by linarith
  have gap : 1/x < 1/(2*(h:ℝ)*((h:ℝ)*1+1)) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    simpa only [mul_one] using (show 2*(h:ℝ)*((h:ℝ)+1) < x by linarith only [sep,hx])
  have tail := CurveAllTaskLower.tail_small (L:=1) (m:=m) hh (by decide) (by linarith only [hx] : 4≤x)
    (by simpa only [Nat.cast_one,mul_one] using sep) radix
  have lower := CurveAllTaskLower.binary_block n h 1 m R hh (by decide) hm
    (by simpa only [Nat.mul_one] using (show R ≤ h by exact_mod_cast (fast.trans depth)))
    (by simpa only [Nat.mul_one,pow_one] using fit) (1/x) (by simpa only [Nat.cast_one] using gap)
    tail D t μ q run
  have sqs : ((n:ℝ)/x)^2 ≤ (m:ℝ)^2 := by gcongr
  apply le_trans (div_le_div_of_nonneg_right sqs (by norm_num : (0:ℝ) ≤ 288))
  simpa only [pow_one, sq] using lower

theorem high_budget :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (R : ℕ) (Q : ℝ)
      (D : InputClass) (t : Task) {Ω : Type u} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (q : ℝ), q ≤ Q →
      Q ≤ (n:ℝ)^2/(1000*(Real.log n)^2) →
      HasAlgorithm (n:=n) μ D t (1/Real.log n) R q →
      Real.sqrt (Real.log n)/8 < R := by
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have grows := ((Real.tendsto_exp_div_pow_atTop 2).comp lim).eventually_ge_atTop (4:ℝ)
  filter_upwards [lim.eventually_ge_atTop (64:ℝ), grows] with n hx hgrows
  intro _ R Q D t Ω _ μ _ q paid cheap run
  let x := Real.log (n:ℝ)
  change 64 ≤ x at hx
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have x0 : 0 < x := by linarith
  change 4 ≤ Real.exp x/x^2 at hgrows
  have big := (le_div_iff₀ (sq_pos_of_pos x0)).mp hgrows
  rw [show Real.exp x = (n:ℝ) from Real.exp_log hn0] at big
  by_contra! deadline
  have low := finite_cost hx big deadline D t μ q run
  change Q ≤ (n:ℝ)^2/(1000*x^2) at cheap
  have limit : (n:ℝ)^2/(1000*x^2) = ((n:ℝ)/x)^2/1000 := by rw [div_pow]; ring
  rw [limit] at cheap
  have positive : 0 < ((n:ℝ)/x)^2 := sq_pos_of_pos (div_pos hn0 x0)
  linarith only [low,positive,cheap,paid]

/-- Uniform (x/\sqrt{\log(Q/n)}) lower bound throughout F.7's upper regime. -/
theorem upper_regime :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (R : ℕ) (Q : ℝ)
      (D : InputClass) (t : Task) {Ω : Type u} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (q : ℝ),
      Real.log n/10 ≤ Real.log (Q/n) → q ≤ Q →
      Q ≤ (n:ℝ)^2/(1000*(Real.log n)^2) →
      HasAlgorithm (n:=n) μ D t (1/Real.log n) R q →
      Real.log n/(32*Real.sqrt (Real.log (Q/n))) < R := by
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [lim.eventually_gt_atTop (0:ℝ),high_budget.{u}] with n hx low
  intro _ R Q D t Ω _ μ _ q regime paid cheap run
  let x := Real.log (n:ℝ)
  let f := Real.log (Q/n)
  change 0 < x at hx
  change x/10 ≤ f at regime
  have f0 : 0 < f := by linarith
  have sqrt_le : Real.sqrt x ≤ 4*Real.sqrt f := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    nlinarith only [Real.sq_sqrt hx.le, Real.sq_sqrt f0.le, regime, f0]
  have mult := mul_le_mul_of_nonneg_left sqrt_le (Real.sqrt_nonneg x)
  change x/(32*Real.sqrt f) < R
  apply lt_of_le_of_lt _ (low R Q D t μ q paid cheap run)
  apply (div_le_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.2 f0))).2
  nlinarith only [mult,Real.sq_sqrt hx.le]

#print axioms finite_cost
#print axioms high_budget
#print axioms upper_regime
end Paper01.CurveAllTaskHigh
