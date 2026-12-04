import FrontUpperSetup
import DiagonalDraws

/-! A pathwise bound for the full threshold grid when the clipping parameter
and target width are chosen after the dimension and the budget are given. -/
namespace Paper01.CurveHighUpperBill
open FrontUpperParameters FrontUpperSetup
noncomputable section

def samplingConstant : ℝ := 3000000*64^3
def budgetConstant : ℝ := 8000*(4*samplingConstant+samplingConstant^2)

theorem raw {n : ℕ} {x a s f : ℝ}
    (hn : 4≤n) (xn : x=Real.log (n:ℝ)) (hx : 1≤x)
    (ha : 0<a) (ha1 : a≤1) (hs : 0<s)
    (ei : (delta s)⁻¹ ≤ 64*x) (conf : -Real.log (xi a s) ≤ x)
    (slope : (n:ℝ)^a = Real.exp (f/4))
    (posf : 0≤f)
    (time : (steps a s:ℝ) ≤ 2000*x) (grid : (gridSize s:ℝ) ≤ 4*x) :
    (paid n a s:ℝ) ≤ budgetConstant*(n:ℝ)*Real.exp (f/4)*x^12 := by
  have hnp : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have xp : 0 < x := by linarith
  have e1 : 1 ≤ Real.exp (f/4) := Real.one_le_exp_iff.mpr (by linarith)
  have ep := Real.exp_pos (f/4)
  obtain ⟨small,emp⟩ := DiagonalDraws.finite (b:=a) (ξ:=xi a s) (H:=64)
    hn (xn ▸ hx) ha.le ha1 (delta_pos hs) (by norm_num) (xn ▸ ei) (xn ▸ conf)
  obtain ⟨large,_⟩ := DiagonalDraws.finite (b:=(1/2:ℝ)) (ξ:=xi a s) (H:=64)
    hn (xn ▸ hx) (by norm_num) (by norm_num) (delta_pos hs) (by norm_num)
    (xn ▸ ei) (xn ▸ conf)
  rw [←xn,slope] at small
  rw [←xn,←Real.sqrt_eq_rpow] at large
  rw [←xn] at emp
  change (d n a s:ℝ) ≤ samplingConstant*Real.exp (f/4)*x^5 at small
  change (l n a s:ℝ) ≤ samplingConstant*Real.sqrt n*x^5 at large
  change (k n a s:ℝ) ≤ 6*64^2*x^3 at emp
  have Cp : 0≤samplingConstant := by norm_num [samplingConstant]
  have large2 : (l n a s:ℝ)*(l n a s:ℝ) ≤ samplingConstant^2*(n:ℝ)*x^10 := calc
    _ ≤ (samplingConstant*Real.sqrt n*x^5)*(samplingConstant*Real.sqrt n*x^5) :=
      mul_self_le_mul_self (by positivity) large
    _ = samplingConstant^2*(Real.sqrt n)^2*x^10 := by ring
    _ = _ := by rw [Real.sq_sqrt hnp.le]
  let E := Real.exp (f/4)
  have sm : (d n a s:ℝ) ≤ samplingConstant*E*x^10 := calc
    _ ≤ _ := small
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide : 5 ≤ 10)) (mul_nonneg Cp ep.le)
  have em : (k n a s:ℝ) ≤ samplingConstant*E*x^10 := calc
    _ ≤ 6*64^2*x^3 := emp
    _ ≤ samplingConstant*x^10 := by
      gcongr
      · norm_num [samplingConstant]
      · decide
    _ ≤ samplingConstant*E*x^10 := by gcongr; exact le_mul_of_one_le_right Cp e1
  have lg : (l n a s:ℝ)*(l n a s:ℝ) ≤ samplingConstant^2*n*E*x^10 := by
    apply large2.trans
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) e1) (by positivity)
  have cap : (paid n a s:ℝ) ≤
      (steps a s:ℝ)*(gridSize s*(2*n*(d n a s:ℝ)+(l n a s:ℝ)*(l n a s:ℝ))+
        gridSize s*(2*n*(k n a s:ℝ))) := by
    exact_mod_cast paid_le n a s
  apply cap.trans
  calc
    _ ≤ (2000*x)*((4*x)*(2*n*(samplingConstant*E*x^10) + samplingConstant^2*n*E*x^10)+
          (4*x)*(2*n*(samplingConstant*E*x^10))) := by gcongr
    _ = _ := by dsimp [budgetConstant,E]; ring

/-- Uniformly in the dimension and the chosen budget, the exponential slack
absorbs the polynomial sampling and grid factors. -/
theorem absorb {x f : ℝ} (hx : 1≤x) (hc : budgetConstant ≤ x)
    (hf : 128*Real.log x ≤ f) :
    budgetConstant*Real.exp (f/4)*x^12 ≤ Real.exp f := by
  have xp : 0 < x := by linarith
  have le : 13*Real.log x + f/4 ≤ f := by linarith [Real.log_nonneg hx]
  calc
    _ ≤ x*Real.exp (f/4)*x^12 := by gcongr
    _ = x^13*Real.exp (f/4) := by ring
    _ = Real.exp (13*Real.log x + f/4) := by
      rw [Real.exp_add,show (13:ℝ)=((13:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log xp]
    _ ≤ _ := Real.exp_le_exp.mpr le

#print axioms raw
#print axioms absorb
end
end Paper01.CurveHighUpperBill
