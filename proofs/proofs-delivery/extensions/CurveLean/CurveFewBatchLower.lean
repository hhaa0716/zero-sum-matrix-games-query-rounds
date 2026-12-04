import DiagonalBinaryLower

/-! Appendix H's few-batch lower bound requires a dimension threshold uniform
in both the batch cap and the accuracy. Use the one-gate native collision
bound, with an integer radix chosen separately at every ambient dimension. -/
namespace Paper01.CurveFewBatch
open Filter MeasureTheory BinaryReduction.WholeWindow
universe u

theorem value_cost :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (b : ℕ), 1 ≤ b →
      (b:ℝ) ≤ Real.log n / (128 * Real.log (Real.log n)) →
      ∀ s : ℝ, s < 1/(2*((b:ℝ)+1)) →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (q : ℝ),
      HasAlgorithm (n:=n) μ .binary .value s b q →
      (n:ℝ)*(Real.log n)^8/1728 ≤ q := by
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [lim DiagonalGateParameters.eventual_hypotheses, lim.eventually_ge_atTop (4:ℝ),
    eventually_ge_atTop (1:ℕ)] with n hlog four hn
  let x := Real.log (n:ℝ)
  change 1 ≤ Real.log x ∧ _ at hlog
  change 4 ≤ x at four
  intro _ b hb cap s hs Ω _ μ _ q run
  have b0 : 0 ≤ (b:ℝ) := Nat.cast_nonneg _
  have cap' := (le_div_iff₀ (show 0 < 128*Real.log x by linarith [hlog.1])).mp cap
  have bh : (b:ℝ) ≤ (b:ℝ)*Real.log x := le_mul_of_one_le_right b0 hlog.1
  let D := 2*(b+1)
  have dr : (D:ℝ) = 2*((b:ℝ)+1) := by simp [D]
  have dx : (D:ℝ) ≤ x := by rw [dr]; linarith
  have len : 10*(b:ℝ)*Real.log x ≤ x := by nlinarith only [cap',bh,b0]
  obtain ⟨m,_,fit,expand,radix⟩ :=
    DiagonalInterpolate.bracket (by omega : 0<n) (by dsimp [D]; omega : 0<D) hb
      (x:=x) rfl four dx len
  have hm : 24 ≤ m := by
    have h9 : (4:ℝ)^9 ≤ x^9 := by gcongr
    norm_num at h9
    exact_mod_cast (show (24:ℝ) ≤ m by linarith)
  have fit' : ((1*b+1)*m^b)*(2*1) ≤ n := by
    simpa [D, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using fit
  have cost := DiagFront.binary_block n 1 b m b (by decide) hb hm (by simp) fit'
    s (by simpa using hs) μ q run
  exact DiagonalBudgetArithmetic.normalize dx expand radix cost

/-- Pointwise lower bound on the attainable error radius, at every fixed
positive budget constant and uniformly in the admissible batch counts. -/
theorem radius_lower (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (b : ℕ), 1 ≤ b →
      (b:ℝ) ≤ Real.log n / (128 * Real.log (Real.log n)) →
      ∀ ε : ℝ, ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (q : ℝ),
      q ≤ C*n*(Real.log n)^3 → HasAlgorithm (n:=n) μ .binary .value (2*ε) b q →
      1/(4*((b:ℝ)+1)) ≤ ε := by
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have big := ((tendsto_pow_atTop (α:=ℝ) (by decide : 5 ≠ 0)).comp lim).eventually_gt_atTop (1728*C)
  filter_upwards [value_cost.{u},big,lim.eventually_gt_atTop (0:ℝ)] with n low huge pos
  intro _ b hb bound ε Ω _ μ _ q cap run
  by_contra! small
  have bp : 0 < (b:ℝ)+1 := by positivity
  have sep : 2*ε < 1/(2*((b:ℝ)+1)) := by
    have h := (lt_div_iff₀ (show 0 < 4*((b:ℝ)+1) by positivity)).mp small
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith
  have cost := low b hb bound (2*ε) sep μ q run
  change 1728*C < (Real.log (n:ℝ))^5 at huge
  change 0 < Real.log (n:ℝ) at pos
  have npos : 0 < n := NeZero.pos _
  have strict := mul_lt_mul_of_pos_left huge (show 0 < (n:ℝ)*(Real.log n)^3 by positivity)
  nlinarith only [strict,cost,cap]

#print axioms value_cost
#print axioms radius_lower
end Paper01.CurveFewBatch
