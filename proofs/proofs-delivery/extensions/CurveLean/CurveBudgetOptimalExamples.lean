import CurveBudgetOptimal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The three explicit budgets in the inverse-logarithmic precision
theorem share a dimension threshold. Each calculation includes membership
in the real-budget window as well as the exact scale. -/
namespace Paper01.CurveBudgetOptimal
open Filter
noncomputable section

theorem examples :
    ∀ᶠ n : ℕ in atTop,
      let x := Real.log (n:ℝ)
      let certify := fun (Q v : ℝ) =>
        Q ∈ Set.Icc ((n:ℝ)*x^4) ((n:ℝ)^2/(1000*x^2)) ∧
          x/Real.sqrt (Real.log (Q/n)) = v
      certify ((n:ℝ)*x^4) (x/(2*Real.sqrt (Real.log x))) ∧
        certify ((n:ℝ)*Real.exp (Real.sqrt x)) (x^(3/4:ℝ)) ∧
        certify ((n:ℝ)^(3/2:ℝ)) (Real.sqrt 2*Real.sqrt x) := by
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have grow := ((Real.tendsto_exp_div_pow_atTop 8).comp
    (Real.tendsto_sqrt_atTop.comp lim)).eventually_ge_atTop (1:ℝ)
  filter_upwards [lim.eventually_ge_atTop (32:ℝ), grow, eventually_ge_atTop (1:ℕ)] with n hx hg hn
  let x := Real.log (n:ℝ)
  change 32 ≤ x at hx
  have xp : 0 < x := by linarith
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have sq := Real.sq_sqrt xp.le
  have four : x^4 ≤ Real.exp (Real.sqrt x) := by
    change 1 ≤ Real.exp (Real.sqrt x)/(Real.sqrt x)^8 at hg
    have prod := (le_div_iff₀ (pow_pos (Real.sqrt_pos.mpr xp) 8)).mp hg
    rwa [one_mul, show (Real.sqrt x)^8 = ((Real.sqrt x)^2)^4 by ring, sq] at prod
  have half : Real.sqrt x ≤ x/2 := by
    apply (Real.sqrt_le_left (by positivity)).2
    nlinarith only [hx, mul_nonneg xp.le (show 0 ≤ x-4 by linarith)]
  let a := Real.exp (x/2)
  have cube : (n:ℝ)^(3/2:ℝ) = n*a := by
    rw [Real.rpow_def_of_pos np]
    change Real.exp (x*(3/2)) = (n:ℝ)*Real.exp (x/2)
    rw [show x*(3/2)=x+x/2 by ring, Real.exp_add, show Real.exp x = (n:ℝ) from Real.exp_log np]
  have square : a*a=(n:ℝ) := by
    change Real.exp (x/2)*Real.exp (x/2) = (n:ℝ)
    rw [←Real.exp_add, add_halves, show Real.exp x = (n:ℝ) from Real.exp_log np]
  have next : Real.exp (Real.sqrt x) ≤ a := Real.exp_le_exp.mpr half
  have large : 1000*x^2 ≤ a := by
    apply le_trans _ (four.trans next)
    have x2 : (32:ℝ)^2 ≤ x^2 := by gcongr
    have prod := mul_le_mul_of_nonneg_right x2 (sq_nonneg x)
    nlinarith only [prod,sq_nonneg x]
  have ceiling : (n:ℝ)*a ≤ (n:ℝ)^2/(1000*x^2) := by
    apply (le_div_iff₀ (by positivity : 0 < 1000*x^2)).mpr
    calc
      _ ≤ ((n:ℝ)*a)*a := mul_le_mul_of_nonneg_left large (by dsimp [a]; positivity)
      _ = _ := by rw [mul_assoc,square,pow_two]
  have left := mul_le_mul_of_nonneg_left four np.le
  have right := mul_le_mul_of_nonneg_left next np.le
  have cancel (z : ℝ) : (n:ℝ)*z/n = z := by field_simp
  refine ⟨⟨⟨le_rfl,left.trans (right.trans ceiling)⟩,?_⟩,
    ⟨⟨left,right.trans ceiling⟩,?_⟩,⟨⟨cube ▸ left.trans right,cube ▸ ceiling⟩,?_⟩⟩
  · change x/Real.sqrt (Real.log ((n:ℝ)*x^4/n)) = x/(2*Real.sqrt (Real.log x))
    rw [cancel,Real.log_pow]
    norm_num [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
  · change x/Real.sqrt (Real.log ((n:ℝ)*Real.exp (Real.sqrt x)/n)) = _
    rw [cancel,Real.log_exp]
    have quarter : Real.sqrt (Real.sqrt x) = x^(1/4:ℝ) := by
      simp only [Real.sqrt_eq_rpow,←Real.rpow_mul xp.le]
      norm_num
    rw [quarter, show (3/4:ℝ) = 1-1/4 by norm_num, Real.rpow_sub xp, Real.rpow_one]
  · change x/Real.sqrt (Real.log ((n:ℝ)^(3/2:ℝ)/n)) = _
    rw [cube,cancel, show Real.log a = x/2 from Real.log_exp _,Real.sqrt_div xp.le]
    rw [div_div_eq_mul_div]
    apply (div_eq_iff (Real.sqrt_pos.mpr xp).ne').2
    nlinarith only [congrArg (fun z => Real.sqrt 2*z) sq]

#print axioms examples
end
end Paper01.CurveBudgetOptimal
