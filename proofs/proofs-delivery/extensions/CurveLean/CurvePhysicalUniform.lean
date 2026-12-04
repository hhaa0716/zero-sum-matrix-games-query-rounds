import CurvePhysicalCost

/-! The logarithmic grid is fixed throughout the stated range of input
precisions. The physical sampler is dimensioned separately for each τ. -/
namespace Paper01.CurvePhysicalUniform
open Filter TightGeneralParams CurvePhysicalCost
noncomputable section

theorem resources : ∀ᶠ n : ℕ in atTop,
    1 ≤ Real.log (n:ℝ) ∧ ∀ τ : ℝ, 1/Real.log n ≤ τ → τ ≤ 1 →
    0 < τ/2 ∧ τ/2 ≤ 1 ∧ ∃ B k d : ℕ, 0 < B ∧ 0 < k ∧ 0 < d ∧
      128*Real.log (6*(2*(dimension n:ℝ))^2)/(τ/2)^2 ≤ ((B*k:ℕ):ℝ) ∧
      2*((B*k:ℕ):ℝ)*(1-1/(1+(τ/2)/8)^k)^d ≤ 1/12 ∧
      ((2*B:ℕ):ℝ) ≤ 4100/τ ∧
      ((B*((k*d)^2+2*n*k):ℕ):ℝ) ≤ 24600*n*Real.log n/τ^2 := by
  have lim : Tendsto x atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have pol := ((Real.tendsto_exp_div_pow_atTop 3).comp lim).eventually_ge_atTop (16:ℝ)
  filter_upwards [TightGeneralParams.resources, lim.eventually_ge_atTop 1, pol,
    eventually_ge_atTop (24:ℕ)] with n physical hx hpoly hn
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hx0 : 0 < x n := by linarith
  change 16 ≤ Real.exp (x n)/(x n)^3 at hpoly
  have habs := (le_div_iff₀ (show 0<(x n)^3 by positivity)).mp hpoly
  rw [show Real.exp (x n) = (n:ℝ) from Real.exp_log hn0] at habs
  have dmin := (CurveLiftTolerance.budget hx).1
  have dmax : CurveLiftTolerance.phases n ≤ n := by
    apply Nat.ceil_le.mpr
    change 8 * x n ≤ (n:ℝ)
    have h₁ : 1 ≤ (x n)^2 := one_le_pow₀ hx
    nlinarith only [habs,mul_le_mul_of_nonneg_left h₁ hx0.le,hx0.le]
  have nlo : n ≤ dimension n := by simpa [dimension] using Nat.mul_le_mul_left n dmin
  have nhi : dimension n ≤ n^2 := by simpa [dimension,sq] using Nat.mul_le_mul_left n dmax
  have hNpos : 0 < (dimension n:ℝ) := hn0.trans_le (by exact_mod_cast nlo)
  have hNhi : Real.log (dimension n) ≤ 2*x n := by
    have h := Real.log_le_log hNpos (show (dimension n:ℝ) ≤ (n:ℝ)^2 by exact_mod_cast nhi)
    simpa only [Real.log_pow,Nat.cast_ofNat,x] using h
  refine ⟨hx,?_⟩
  intro τ lower upper
  have hτ : 0 < τ := (one_div_pos.mpr hx0).trans_le lower
  let s := τ/2
  have hs : 0 < s := by dsimp [s]; positivity
  have hs1 : s ≤ 1 := by dsimp [s]; linarith
  have inv : 1/τ ≤ x n := by
    simpa using (one_div_le_one_div_of_le (one_div_pos.mpr hx0) lower)
  have ht : t s ≤ 2*x n := by
    calc
      _ = 2*(1/τ) := by unfold t s; field_simp
      _ ≤ _ := by gcongr
  have ht0 : 0 < t s := one_div_pos.mpr hs
  have hbudget : x n * (t s)^2 ≤ (n:ℝ) := by
    calc
      _ ≤ x n*(2*x n)^2 := by gcongr
      _ ≤ 16*(x n)^3 := by nlinarith only [pow_nonneg hx0.le 3]
      _ ≤ _ := habs
  obtain ⟨r,q⟩ := physical s hs hs1 hbudget
  obtain ⟨hk,hB,_,_,_⟩ := TightGeneralParams.finite hn hx hs hs1
  obtain ⟨hd,tail⟩ := TightGeometric.tail_actual hn hx hs hs1
  refine ⟨hs,hs1,blocks s,width n s,draws n s,hB,hk,hd,?_,tail,?_,?_⟩
  · have h24 : Real.log (24:ℝ) ≤ x n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hterm : Real.log (6*(2*(dimension n:ℝ))^2) ≤ 5*x n := by
      rw [show 6*(2*(dimension n:ℝ))^2 = 24*(dimension n:ℝ)^2 by ring,
        Real.log_mul (by norm_num) (pow_ne_zero 2 hNpos.ne'), Real.log_pow]
      norm_num
      linarith
    have hb : 1024*t s ≤ (blocks s:ℝ) := Nat.le_ceil _
    have hw : x n*t s ≤ (width n s:ℝ) := Nat.le_ceil _
    change 128*Real.log (6*(2*(dimension n:ℝ))^2)/s^2 ≤ _
    calc
      _ = 128*Real.log (6*(2*(dimension n:ℝ))^2)*(t s)^2 := by unfold t; ring
      _ ≤ 128*(5*x n)*(t s)^2 := by gcongr
      _ ≤ (1024*t s)*(x n*t s) := by nlinarith only [mul_nonneg hx0.le (sq_nonneg (t s))]
      _ ≤ _ := by push_cast; exact mul_le_mul hb hw (by positivity) (by positivity)
  · calc
      _ ≤ 2050 / s := r
      _ = 4100/τ := by unfold s; field_simp; ring
  · calc
      _ ≤ 6150*n*x n/s^2 := q
      _ = _ := by unfold x s; field_simp; ring

#print axioms resources
end
end Paper01.CurvePhysicalUniform
