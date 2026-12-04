import DiagonalBudgetArithmetic
import DiagonalGateParameters
import DiagonalInterpolate
import DiagFrontBridge

/-! The fixed-dimension collision bound, with all parameter losses controlled
uniformly along the inverse-logarithmic accuracy curve. -/
namespace Paper01.DiagonalBinaryLower
open Filter MeasureTheory BinaryReduction.WholeWindow
universe u

/-- At every sufficiently large dimension a short protocol must exceed a
universal explicit super-budget, even for value alone on binary matrices. -/
theorem every_dimension :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (R : ℕ),
      (R : ℝ) ≤ Real.log n / (64 * Real.sqrt (Real.log (Real.log n))) →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (q : ℝ), HasAlgorithm (n:=n) μ .binary .value (1 / Real.log n) R q →
        (n : ℝ) * (Real.log n)^8 / 1728 ≤ q := by
  have lim : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [lim DiagonalGateParameters.eventual_hypotheses,
      lim.eventually_ge_atTop (4 : ℝ), eventually_ge_atTop (1 : ℕ)] with n good hx hn
  intro _ R deadline Ω _ μ _ q run
  let x := Real.log (n:ℝ)
  change 1 ≤ Real.log x ∧ 16 * Real.log x ≤ x at good
  change 4 ≤ x at hx
  obtain ⟨h,L,hh,hL,gap,length,clock⟩ := DiagonalGateParameters.choose x good.1 good.2
  let D := 2*h*(h*L+1)
  have hDp : 0 < D := by dsimp [D]; positivity
  have hDr : (D:ℝ) = 2*(h:ℝ)*((h:ℝ)*L+1) := by simp [D]
  have budget_len : 10*(L:ℝ)*Real.log x ≤ x := by
    have t := (le_div_iff₀ (show 0<16*Real.log x by linarith [good.1])).mp length
    nlinarith only [t, mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) (show 0 ≤ Real.log x by linarith [good.1])]
  obtain ⟨m,_,fit,expand,radix⟩ :=
    DiagonalInterpolate.bracket (by omega : 0<n) hDp hL rfl hx (hDr.trans_lt gap).le budget_len
  have hm : 24 ≤ m := by
    have h9 : (4:ℝ)^9 ≤ x^9 := by gcongr
    norm_num at h9
    exact_mod_cast (show (24 : ℝ) ≤ m by linarith)
  have rounds : R ≤ h*L := by
    exact_mod_cast deadline.trans clock
  have actualFit : ((h*L+1)*m^L)*(2*h) ≤ n := by
    simpa [D, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using fit
  have hs : 1/x < 1/(2*(h:ℝ)*((h:ℝ)*L+1)) := by
    apply one_div_lt_one_div_of_lt _ gap
    rw [←hDr]
    exact_mod_cast hDp
  have raw := DiagFront.binary_block n h L m R hh hL hm rounds actualFit (1/x) hs μ q run
  exact DiagonalBudgetArithmetic.normalize (hDr.trans_lt gap).le expand radix raw

/-- The budget multiplicative constant is chosen before the dimension.
The dimension threshold is uniform over batch limits, algorithms and private
probability spaces. -/
theorem budget_lower (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (R : ℕ)
      {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (q : ℝ), q ≤ C * n * (Real.log n)^7 →
      HasAlgorithm (n:=n) μ .binary .value (1 / Real.log n) R q →
      Real.log n / (64 * Real.sqrt (Real.log (Real.log n))) < R := by
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [every_dimension.{u}, lim.eventually_gt_atTop (1728*C),
    lim.eventually_gt_atTop (0:ℝ)] with n hbudget large pos
  intro inst R Ω _ μ _ q cheap run
  by_contra! time
  have expense := hbudget R time μ q run
  have mult : 0 < (n:ℝ) * (Real.log n)^7 := by
    have npos : 0<n := Nat.pos_of_ne_zero (NeZero.ne n)
    positivity
  have strict := mul_lt_mul_of_pos_left (show 1728*C < Real.log n from large) mult
  nlinarith only [expense,cheap,strict]

#print axioms every_dimension
#print axioms budget_lower
end Paper01.DiagonalBinaryLower
