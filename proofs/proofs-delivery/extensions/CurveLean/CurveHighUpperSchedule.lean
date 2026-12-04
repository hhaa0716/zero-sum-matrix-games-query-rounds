import FrontUpperParameters
import DiagonalGateParameters

namespace Paper01.CurveHighUpperSchedule
open Filter FrontUpperParameters
noncomputable section

theorem bounds :
    ∀ᶠ n : ℕ in atTop, ∀ f : ℝ, 128*Real.log (Real.log n) ≤ f → f ≤ Real.log n →
      let x := Real.log (n:ℝ)
      let a := f/(4*x)
      let s := 1/x
      0 < a ∧ a ≤ 1/2 ∧ 0 < s ∧ (delta s)⁻¹ ≤ 64*x ∧
        -Real.log (xi a s) ≤ x ∧ (steps a s:ℝ) ≤ 2000*x ∧ (gridSize s:ℝ) ≤ 4*x ∧
        (FrontGridRate.rounds a s:ℝ) ≤ 1548*(x/Real.sqrt f) := by
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [lim DiagonalGateParameters.eventual_hypotheses,
    lim.eventually_ge_atTop (2*Real.log 200000), lim.eventually_ge_atTop 1] with n y big one
  let x := Real.log (n:ℝ)
  change 1≤Real.log x ∧ 16*Real.log x≤x at y
  change 1≤x at one
  change 2*Real.log 200000≤x at big
  have xp : 0<x := by linarith
  intro f low high
  change 128*Real.log x≤f at low
  change f≤x at high
  have fp : 0<f := by linarith [y.1]
  let a := f/(4*x)
  let s := 1/x
  have ap : 0<a := div_pos fp (by positivity)
  have amax : a ≤ 1/2 := (div_le_iff₀ (by positivity : 0<4*x)).2 (by linarith)
  have sp : 0<s := one_div_pos.mpr xp
  have s1 : s≤1 := (div_le_one xp).2 one
  have eta : (delta s)⁻¹ ≤ 64*x := by dsimp [delta,s]; field_simp; norm_num
  have formula : Real.sqrt (a*s) = Real.sqrt f/(2*x) := by
    have eq : a*s = f/(2*x)^2 := by dsimp [a,s]; field_simp; ring
    rw [eq,Real.sqrt_div fp.le,Real.sqrt_sq (by positivity : 0≤2*x)]
  have base := FrontGridRate.rounds_le ap (amax.trans (by norm_num)) sp s1
  rw [formula] at base
  have rs : (FrontGridRate.rounds a s:ℝ) ≤ 1548*(x/Real.sqrt f) := by
    apply base.trans_eq
    rw [div_div_eq_mul_div]
    ring
  have sr : 1≤Real.sqrt f := Real.one_le_sqrt.mpr (by linarith [y.1])
  have tx : (steps a s:ℝ) ≤ 2000*x := by
    have id : (FrontGridRate.rounds a s:ℝ) = 2*(steps a s:ℝ) := by
      simp [FrontGridRate.rounds,steps]
    have xx := div_le_self xp.le sr
    rw [id] at rs
    linarith
  have gx : (gridSize s:ℝ) ≤ 4*x := by
    have g : 2/s=2*x := by dsimp [s]; field_simp
    simp only [gridSize,FrontGridRate.intervals,Nat.cast_add,Nat.cast_one,g]
    linarith [(Nat.ceil_lt_add_one (show 0≤2*x by positivity)).le]
  have invconf : -Real.log (xi a s) ≤ x := by
    unfold xi
    rw [one_div,Real.log_inv,neg_neg]
    let Z := 18*((gridSize s:ℝ)+1)*((steps a s:ℝ)+1)
    have cap : Z ≤ 200000*x^2 := calc
      _ ≤ 18*(5*x)*(2001*x) := by
        dsimp only [Z]
        gcongr <;> linarith
      _ ≤ _ := by nlinarith only [sq_nonneg x]
    have m := Real.log_le_log (show 0<Z by dsimp [Z]; positivity) cap
    have ex : Real.log (200000*x^2) = Real.log 200000+2*Real.log x := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero _ xp.ne'),Real.log_pow]
      norm_num
    rw [ex] at m
    change Real.log Z ≤ x
    linarith [y.2]
  exact ⟨ap,amax,sp,eta,invconf,tx,gx,rs⟩

#print axioms bounds
end
end Paper01.CurveHighUpperSchedule
