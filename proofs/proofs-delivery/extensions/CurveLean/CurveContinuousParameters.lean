import DiagonalInterpolate

/-! Uniform integer gate, prefix and radix estimates at every intermediate
budget exponent. The choices are made after both n and f have been specified. -/
namespace Paper01.CurveContinuousParameters

private theorem floor_bounds (t : ℝ) (ht : 1 ≤ t) :
    0 < ⌊t⌋₊ ∧ (⌊t⌋₊ : ℝ) ≤ t ∧ t ≤ 2*(⌊t⌋₊ : ℝ) := by
  have pos := Nat.floor_pos.mpr ht
  have one : (1:ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast pos
  exact ⟨pos,Nat.floor_le (by linarith),by linarith [Nat.lt_floor_add_one t]⟩

theorem gates (x f : ℝ) (hy : 1 ≤ Real.log x) (low : 4*Real.log x ≤ f)
    (high : f ≤ x/10) :
    ∃ h L : ℕ, 0<h ∧ 0<L ∧
      2*(h:ℝ)*((h:ℝ)*L+1) ≤ x/2 ∧ 4*f*L ≤ x ∧
      x/(32*Real.sqrt f) ≤ (h:ℝ)*L := by
  have f4 : 4 ≤ f := by linarith
  have fp : 0 < f := by linarith
  let r := Real.sqrt f
  have rp : 0 < r := Real.sqrt_pos.mpr fp
  have r2 : r^2 = f := Real.sq_sqrt fp.le
  have rge : 2 ≤ r := Real.le_sqrt_of_sq_le (by norm_num; exact f4)
  obtain ⟨hh,hu,hl⟩ := floor_bounds (r/2) (by linarith)
  obtain ⟨hp,lu,ll⟩ := floor_bounds (x/(4*f)) ((le_div_iff₀ (by positivity)).2 (by linarith))
  let h := ⌊r/2⌋₊
  let L := ⌊x/(4*f)⌋₊
  change (h:ℝ) ≤ r/2 at hu
  change r/2 ≤ 2*(h:ℝ) at hl
  change (L:ℝ) ≤ x/(4*f) at lu
  change x/(4*f) ≤ 2*(L:ℝ) at ll
  have Lu := (le_div_iff₀ (show 0 < 4*f by positivity)).mp lu
  have Ll := (div_le_iff₀ (show 0 < 4*f by positivity)).mp ll
  have hs : (2*(h:ℝ))^2 ≤ r^2 := (sq_le_sq₀ (by positivity) rp.le).2 (by linarith)
  have hr : r ≤ f := by nlinarith only [r2,mul_nonneg rp.le (show 0 ≤ r-1 by linarith)]
  have hfl : f*(L:ℝ) ≤ 4*(h:ℝ)*r*L := by
    have t := mul_le_mul_of_nonneg_right (show r ≤ 4*(h:ℝ) by linarith) rp.le
    have t' := mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (α:=ℝ) L)
    rw [← r2]
    nlinarith only [t']
  refine ⟨h,L,hh,hp,?_,by linarith only [Lu],?_⟩
  · have k := mul_le_mul_of_nonneg_right (hs.trans_eq r2) (Nat.cast_nonneg (α:=ℝ) L)
    nlinarith only [k,Lu,hu,hr,high]
  · apply (div_le_iff₀ (show 0 < 32*r by positivity)).2
    nlinarith only [Ll,hfl]

theorem alphabet {n d L m : ℕ} {x f : ℝ}
    (xn : x = Real.log (n:ℝ)) (hn : 0 < n)
    (x4 : 4 ≤ x) (log_small : 16*Real.log x ≤ x)
    (dim : (d:ℝ) ≤ x) (len : 4*f*L ≤ x)
    (fills : (n:ℝ) ≤ 3*(d:ℝ)*(m:ℝ)^L) :
    Real.exp (2*f) ≤ (m:ℝ) := by
  have xp : 0<x := by linarith
  have npos : 0 < (n:ℝ) := by exact_mod_cast hn
  have sy : 3*x ≤ Real.exp (2*Real.log x) := by
    rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.exp_nat_mul, Real.exp_log xp]
    nlinarith only [mul_nonneg xp.le (show 0 ≤ x-3 by linarith)]
  by_contra! lt
  have p : (m:ℝ)^L ≤ (Real.exp (2*f))^L := pow_le_pow_left₀ (by positivity) lt.le L
  have cmp : (n:ℝ) ≤ Real.exp (2*Real.log x + (L:ℝ)*(2*f)) := calc
    _ ≤ 3*(d:ℝ)*(m:ℝ)^L := fills
    _ ≤ 3*x*(Real.exp (2*f))^L := by gcongr
    _ ≤ Real.exp (2*Real.log x) * (Real.exp (2*f))^L := by gcongr
    _ = _ := by rw [Real.exp_add,Real.exp_nat_mul]
  have impossible : Real.exp (2*Real.log x + (L:ℝ)*(2*f)) < n := calc
    _ < Real.exp x := Real.exp_lt_exp.mpr (by linarith only [log_small,len,x4])
    _ = n := xn ▸ Real.exp_log npos
  linarith

#print axioms gates
#print axioms alphabet
end Paper01.CurveContinuousParameters
