import DiagonalGateParameters
import DiagonalInterpolate
import NearBoards

/-! Parameters of the padded endpoint hard family at every input dimension.
The old radix interpolation is applied with the fixed inflation factor two. -/
namespace Paper01.GapEndLowerParam
open Filter

structure Scale (N : ℕ) (x : ℝ) where
  r : ℕ
  m : ℕ
  l : ℕ
  rpos : 0 < r
  lpos : 0 < l
  radix : 2 ≤ m
  twice : 2*r ≤ m^r
  room : 2*m^r ≤ N
  fit : m^r+l ≤ N
  expand : (N:ℝ) ≤ 6*(m:ℝ)^r
  large : x^9/2 ≤ (m:ℝ)
  depth : x/(32*Real.log x) ≤ (r:ℝ)
  short : (r:ℝ)*(16*Real.log x) ≤ x
  rsmall : (r:ℝ) ≤ x
  denom : x/2 ≤ (r:ℝ)+l ∧ (r:ℝ)+l < x

theorem choose {N : ℕ} {x : ℝ} (hn : 0 < N) (hx : x=Real.log (N:ℝ))
    (h4 : 4 ≤ x) (hy : 1 ≤ Real.log x) (hxy : 16*Real.log x ≤ x) :
    Nonempty (Scale N x) := by
  let y := Real.log x
  let r := ⌊x/(16*y)⌋₊
  let l := ⌊3*x/4⌋₊
  have x0 : 0 < x := by linarith
  have y1 : 1 ≤ y := hy
  have y0 : 0 < y := by linarith
  have hp : 1 ≤ x/(16*y) := (le_div_iff₀ (by positivity)).2 (by simpa [y] using hxy)
  have rp : 0 < r := Nat.floor_pos.mpr hp
  have r1 : 1 ≤ (r:ℝ) := by exact_mod_cast rp
  have rf : (r:ℝ) ≤ x/(16*y) := Nat.floor_le (by positivity)
  have rg := Nat.lt_floor_add_one (x/(16*y))
  change x/(16*y) < (r:ℝ)+1 at rg
  have rby : (r:ℝ)*(16*y) ≤ x := (le_div_iff₀ (by positivity)).mp rf
  have r16 : 16*(r:ℝ) ≤ x := by
    nlinarith only [rby,mul_nonneg (sub_nonneg.mpr y1) (Nat.cast_nonneg (α:=ℝ) r)]
  have depth : x/(32*y) ≤ (r:ℝ) := by
    have h := (div_lt_iff₀ (show 0 < 16*y by positivity)).mp rg
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [h,mul_nonneg (sub_nonneg.mpr r1) y0.le]
  have lp : 0 < l := Nat.floor_pos.mpr (by linarith)
  have lf : (l:ℝ) ≤ 3*x/4 := Nat.floor_le (by positivity)
  have lg := Nat.lt_floor_add_one (3*x/4)
  change 3*x/4 < (l:ℝ)+1 at lg
  have budget : 10*(r:ℝ)*Real.log x ≤ x := by
    change 10*(r:ℝ)*y ≤ x
    nlinarith only [rby,mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) y0.le]
  obtain ⟨m,hm,fit,expand,large⟩ := DiagonalInterpolate.bracket
    (D:=2) hn (by decide) rp hx h4 (by exact_mod_cast (show (2:ℝ) ≤ x by linarith)) budget
  have x9 : 2*x ≤ x^9 := by
    have t := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) h4 8
    rw [pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_right t x0.le,x0.le]
  have xm : x ≤ (m:ℝ) := by linarith only [x9,large]
  have rl : 2*r ≤ m := by
    exact_mod_cast (show 2*(r:ℝ) ≤ m by linarith only [r16,xm,r1])
  have lm : l ≤ m := by exact_mod_cast (show (l:ℝ) ≤ m by linarith)
  have mm := Nat.le_self_pow rp.ne' m
  exact ⟨⟨r,m,l,rp,lp,hm,rl.trans mm,fit,by omega,by norm_num at expand ⊢; exact expand,large,
    depth,rby,by linarith only [r16,r1],by constructor <;> linarith⟩⟩

theorem eventual_scale : ∀ᶠ N : ℕ in atTop, Nonempty (Scale N (Real.log N)) := by
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [lim DiagonalGateParameters.eventual_hypotheses,
    lim.eventually_ge_atTop (4:ℝ), eventually_ge_atTop (1:ℕ)] with N h h4 hN
  exact choose (by omega) rfl h4 h.1 h.2

def sizes (m r a : ℕ) := m^(r-a)

theorem layers {N : ℕ} {x : ℝ} (s : Scale N x) :
    NearBoards.Thresholds (s.m^s.r) s.r (sizes s.m s.r) := by
  refine ⟨s.rpos,by have h:=s.twice; omega,by simp [sizes],by simp [sizes],?_⟩
  intro a ha
  have e : s.r-a=(s.r-(a+1))+1 := by omega
  unfold sizes
  rw [e,pow_succ]
  have p : 0 < s.m^(s.r-(a+1)) := pow_pos (by have h:=s.radix; omega) _
  nlinarith only [Nat.mul_le_mul_left (s.m^(s.r-(a+1))) s.radix,p]

noncomputable def collision (m r : ℕ) : ℝ := (r:ℝ)/((m^r-r:ℕ):ℝ)/(m:ℝ)

theorem ratios {N : ℕ} {x : ℝ} (s : Scale N x) (a : ℕ) (ha : a < s.r) :
    (s.r:ℝ)/((s.m^s.r-s.r:ℕ):ℝ)*(sizes s.m s.r (a+1):ℝ)/(sizes s.m s.r a:ℝ)
      = collision s.m s.r := by
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast (show 0<s.m by have h:=s.radix; omega)
  have e : s.r-a=(s.r-(a+1))+1 := by omega
  simp only [sizes,collision,Nat.cast_pow,e,pow_succ]
  field_simp
  push_cast
  ring

#print axioms eventual_scale
#print axioms ratios
end Paper01.GapEndLowerParam
