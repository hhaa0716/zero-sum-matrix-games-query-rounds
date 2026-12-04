import CurveLiftTolerance
import TightTails

/-! The projected sampler uses the physical dimension to size its rectangles.
The virtual dimension affects only the exponent in the terminal failure bound.
The constant in the horizon already pays for replacing n by n² there. -/
namespace Paper01.CurvePhysicalCost
open Filter TightGeneralParams
noncomputable section

def dimension (n : ℕ) := n * CurveLiftTolerance.phases n
def accuracy (n : ℕ) : ℝ := 1/(2 * Real.log (dimension n))

theorem resources : ∀ᶠ n : ℕ in atTop,
    1 ≤ Real.log (n:ℝ) ∧ 0 < accuracy n ∧ accuracy n ≤ 1 ∧
    ∃ B k d : ℕ, 0 < B ∧ 0 < k ∧ 0 < d ∧
      128*Real.log (6*(2*(dimension n:ℝ))^2)/(accuracy n)^2 ≤ ((B*k:ℕ):ℝ) ∧
      2*((B*k:ℕ):ℝ)*(1-1/(1+accuracy n/8)^k)^d ≤ 1/12 ∧
      ((2*B:ℕ):ℝ) ≤ 8200 * Real.log n ∧
      ((B*((k*d)^2+2*n*k):ℕ):ℝ) ≤ 98400*n*(Real.log n)^3 := by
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
  have hNlo : x n ≤ Real.log (dimension n) := Real.log_le_log hn0 (by exact_mod_cast nlo)
  have hNpos : 0 < (dimension n:ℝ) := hn0.trans_le (by exact_mod_cast nlo)
  have hNhi : Real.log (dimension n) ≤ 2*x n := by
    have h := Real.log_le_log hNpos (show (dimension n:ℝ) ≤ (n:ℝ)^2 by exact_mod_cast nhi)
    simpa only [Real.log_pow,Nat.cast_ofNat,x] using h
  have hL : 0 < Real.log (dimension n) := hx0.trans_le hNlo
  have hL1 : 1 ≤ Real.log (dimension n) := hx.trans hNlo
  let s := accuracy n
  have hs : 0 < s := one_div_pos.mpr (mul_pos (by norm_num) hL)
  have hs1 : s ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2*Real.log (dimension n))).2 (by linarith)
  have ht : t s = 2*Real.log (dimension n) := by
    simp [s,t,accuracy]
  have hbudget : x n * (t s)^2 ≤ (n:ℝ) := by
    rw [ht]
    calc
      _ ≤ x n * (2*(2*x n))^2 := by gcongr
      _ = 16*(x n)^3 := by ring
      _ ≤ _ := habs
  obtain ⟨r,q⟩ := physical s hs hs1 hbudget
  obtain ⟨hk,hB,_,_,_⟩ := TightGeneralParams.finite hn hx hs hs1
  obtain ⟨hd,tail⟩ := TightGeometric.tail_actual hn hx hs hs1
  refine ⟨hx,hs,hs1,blocks s,width n s,draws n s,hB,hk,hd,?_,tail,?_,?_⟩
  · have h24 : Real.log (24:ℝ) ≤ x n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hterm : Real.log (6*(2*(dimension n:ℝ))^2) ≤ 5*x n := by
      rw [show 6*(2*(dimension n:ℝ))^2 = 24*(dimension n:ℝ)^2 by ring,
        Real.log_mul (by norm_num) (pow_ne_zero 2 hNpos.ne'), Real.log_pow]
      norm_num
      linarith
    have hb : 1024*t s ≤ (blocks s:ℝ) := Nat.le_ceil _
    have hw : x n*t s ≤ (width n s:ℝ) := Nat.le_ceil _
    have ht0 : 0 < t s := one_div_pos.mpr hs
    change 128*Real.log (6*(2*(dimension n:ℝ))^2)/s^2 ≤ _
    calc
      _ = 128*Real.log (6*(2*(dimension n:ℝ))^2)*(t s)^2 := by unfold t; ring
      _ ≤ 128*(5*x n)*(t s)^2 := by gcongr
      _ ≤ (1024*t s)*(x n*t s) := by nlinarith only [mul_nonneg hx0.le (sq_nonneg (t s))]
      _ ≤ _ := by push_cast; exact mul_le_mul hb hw (by positivity) (by positivity)
  · calc
      _ ≤ 2050 / s := r
      _ = 4100 * Real.log (dimension n) := by rw [show 2050/s = 2050*t s by unfold t; ring, ht]; ring
      _ ≤ _ := by change _ ≤ 8200*x n; linarith
  · calc
      _ ≤ 6150*n*x n/s^2 := q
      _ = 6150*n*x n*(t s)^2 := by unfold t; ring
      _ ≤ 6150*n*x n*(2*(2*x n))^2 := by rw [ht]; gcongr
      _ = _ := by unfold x; ring

#print axioms resources
end
end Paper01.CurvePhysicalCost
