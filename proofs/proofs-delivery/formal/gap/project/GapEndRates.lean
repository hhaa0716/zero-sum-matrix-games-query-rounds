import GapEndMargin

/-! Public powers, ceilings, hard phase count, and finite failure budget. -/
namespace Paper01.GapEndRates
noncomputable section

def steps (x d : ℝ) := ⌈2048*d*x^2⌉₊
def block (x : ℝ) := ⌈x*Real.log x⌉₊
def pool (x : ℝ) := ⌈4*Real.sqrt x*(block x:ℝ)⌉₊
def phases (x d : ℝ) := ⌈3000*d*x/Real.log x⌉₊
def t (d : ℝ) := 1/(100*d)
def drift (x d : ℝ) := x+(-Real.log (1-t d))*(steps x d:ℝ)*(d/x)

theorem finite (x d : ℝ) (hx : 200000 ≤ x) (hy : 1 ≤ Real.log x)
    (hd : 1 ≤ d) (hd' : d ≤ Real.sqrt (Real.log x)) :
    0 < block x ∧ 1 < Real.sqrt x ∧
    2048*d*x^2 ≤ (steps x d:ℝ) ∧
    4*Real.sqrt x*(block x:ℝ) ≤ (pool x:ℝ) ∧
    (steps x d:ℝ)/block x + drift x d / Real.log (Real.sqrt x) < phases x d ∧
    (phases x d:ℝ) * Real.exp (-(block x:ℝ)) ≤ 1/12 ∧
    (phases x d:ℝ) ≤ 3001*d*x/Real.log x ∧
    (phases x d:ℝ)*((pool x:ℝ)+block x) ≤ 40000*d*x^2*Real.sqrt x := by
  let y := Real.log x
  have xp : 0<x := by linarith
  have dp : 0<d := by linarith
  have yp : 0<y := by dsimp [y]; linarith
  have yx : y ≤ x := by linarith only [Real.log_le_sub_one_of_pos xp]
  have h1 : 1 ≤ y := hy
  have dly : d ≤ y := hd'.trans (by
    have he := Real.sq_sqrt (le_of_lt yp)
    have hn := Real.sqrt_nonneg y
    nlinarith only [he,hn,h1,sq_nonneg (Real.sqrt y - 1)])
  have xo : 1≤x := by linarith
  have xx : 1≤x^2 := one_le_pow₀ xo
  have xy : 1≤x*y := one_le_mul_of_one_le_of_one_le xo h1
  have sqrtx : 1 < Real.sqrt x := by
    nlinarith only [Real.sq_sqrt xp.le,Real.sqrt_nonneg x,hx,
      sq_nonneg (Real.sqrt x - 1)]
  have rd := Real.log_sqrt xp.le
  have logarithm : Real.log (Real.sqrt x) = y/2 := by
    exact rd
  have Tlo : 2048*d*x^2 ≤ (steps x d:ℝ) := Nat.le_ceil _
  have Thi : (steps x d:ℝ) ≤ 2049*d*x^2 := by
    have sp := Nat.ceil_lt_add_one (show 0≤2048*d*x^2 by positivity)
    have u := one_le_mul_of_one_le_of_one_le hd xx
    dsimp only [steps]
    linarith only [sp,u]
  have mlo : x*y ≤ (block x:ℝ) := Nat.le_ceil _
  have mhi : (block x:ℝ) ≤ 2*x*y := by
    have sp := Nat.ceil_lt_add_one (show 0≤x*y by positivity)
    dsimp only [block,y] at *
    linarith only [sp,xy]
  have mp : 0<(block x:ℝ) := by linarith
  have pLo : 4*Real.sqrt x*(block x:ℝ) ≤ (pool x:ℝ) := Nat.le_ceil _
  have pHi : (pool x:ℝ)+(block x:ℝ) ≤ 12*x*y*Real.sqrt x := by
    have sp := Nat.ceil_lt_add_one (show 0≤4*Real.sqrt x*(block x:ℝ) by positivity)
    have m₁ := mul_le_mul_of_nonneg_right mhi (Real.sqrt_nonneg x)
    have m₂ := mul_le_mul_of_nonneg_left sqrtx.le (show 0≤x*y by positivity)
    dsimp only [pool]
    nlinarith only [sp,m₁,m₂,mhi,xy]
  have hlo : 3000*d*x/y ≤ (phases x d:ℝ) := Nat.le_ceil _
  have hhi : (phases x d:ℝ) ≤ 3001*d*x/y := by
    have sp := Nat.ceil_lt_add_one (show 0≤3000*d*x/y by positivity)
    have dd := mul_le_mul_of_nonneg_right hd xp.le
    dsimp only [phases]
    apply (le_div_iff₀ yp).2
    have hs := (lt_div_iff₀ yp).mp (show (⌈3000*d*x/y⌉₊:ℝ)-1 < 3000*d*x/y by linarith only [sp])
    nlinarith only [hs,yx,dd]
  have td : t d*(100*d)=1 := by unfold t; field_simp
  have tp : 0<t d := by unfold t; positivity
  have ts : t d≤1/10 := by nlinarith only [td,mul_le_mul_of_nonneg_left hd tp.le]
  have boundA := (GapEndMargin.log_scale tp ts).2.2.2.2
  have a99 : (-Real.log (1-t d))*(99*d) ≤ 1 := by
    have kk := (le_div_iff₀ (show 0<1-t d by linarith)).1 boundA
    have plus := mul_le_mul_of_nonneg_right kk (show 0≤100*d by positivity)
    have eq₁ := congrArg (fun r : ℝ => (-Real.log (1-t d))*r) td
    change (-Real.log (1-t d))*(t d*(100*d)) = (-Real.log (1-t d))*1 at eq₁
    have an := Real.log_nonpos (by linarith : 0≤1-t d) (by linarith : 1-t d≤1)
    have hh := mul_le_mul_of_nonneg_left hd (show 0≤ -Real.log (1-t d) by linarith)
    nlinarith only [td,plus,eq₁,hh]
  have dcap : drift x d ≤ 22*d*x := by
    have an := Real.log_nonpos (by linarith : 0≤1-t d) (by linarith : 1-t d≤1)
    have h₁ := mul_le_mul_of_nonneg_left Thi (mul_nonneg (neg_nonneg.mpr an) dp.le)
    have h₂ := mul_le_mul_of_nonneg_right a99 (show 0≤d*x^2 by positivity)
    have dx := mul_le_mul_of_nonneg_right hd (sq_nonneg x)
    unfold drift
    rw [← mul_div_assoc]
    suffices h : -Real.log (1-t d)*(steps x d:ℝ)*d/x ≤ 22*d*x-x by
      linarith only [h]
    apply (div_le_iff₀ xp).2
    nlinarith only [h₁,h₂,dx]
  have tc : (steps x d:ℝ)/block x ≤ 2049*d*x/y := by
    apply (div_le_div_iff₀ mp yp).2
    have h₁ := mul_le_mul_of_nonneg_right Thi yp.le
    have h₂ := mul_le_mul_of_nonneg_right mlo (show 0≤2049*d*x by positivity)
    nlinarith only [h₁,h₂]
  have dc : drift x d/Real.log (Real.sqrt x) ≤ 44*d*x/y := by
    rw [logarithm]
    apply (div_le_div_iff₀ (by positivity) yp).2
    nlinarith only [mul_le_mul_of_nonneg_right dcap yp.le]
  have cap : (steps x d:ℝ)/block x + drift x d/Real.log (Real.sqrt x) < phases x d := by
    have strict : 2049*d*x/y+44*d*x/y < 3000*d*x/y := by
      rw [← add_div,div_lt_div_iff_of_pos_right yp]
      nlinarith only [mul_pos dp xp]
    exact ((add_le_add tc dc).trans_lt strict).trans_le hlo
  have Hx : (phases x d:ℝ) ≤ 3001*x := hhi.trans ((div_le_iff₀ yp).2 (by
    nlinarith only [mul_le_mul_of_nonneg_right dly xp.le]))
  have tail : (phases x d:ℝ)*Real.exp (-(block x:ℝ)) ≤ 1/12 := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).2
    have mge : x ≤ (block x:ℝ) := (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 xp.le :
        x≤x*y).trans mlo
    have ee := Real.add_one_le_exp ((block x:ℝ)/2)
    have ev : x/2 ≤ Real.exp ((block x:ℝ)/2) := by linarith
    have sqb := pow_le_pow_left₀ (by positivity : 0≤x/2) ev 2
    have exp2 : Real.exp ((block x:ℝ)/2)^2 = Real.exp (block x:ℝ) := by
      rw [sq,←Real.exp_add]; congr 1; ring
    rw [exp2] at sqb
    nlinarith only [sqb,Hx,mul_le_mul_of_nonneg_right hx xp.le]
  refine ⟨by exact_mod_cast mp,sqrtx,Tlo,pLo,cap,tail,hhi,?_⟩
  have hb := mul_le_mul hhi pHi (by positivity) (by positivity)
  have cancel : 3001*d*x/y*(12*x*y*Real.sqrt x) = 36012*d*x^2*Real.sqrt x := by
    field_simp; ring
  rw [cancel] at hb
  exact hb.trans (by nlinarith only [mul_nonneg (mul_nonneg dp.le (sq_nonneg x)) (Real.sqrt_nonneg x)])

#print axioms finite
end
end Paper01.GapEndRates
