import FareyLowerRate
import NearExpectedRates

/-! Uniform choice of the rounded hidden layers and capped collision budget.
The cutoff on the ambient dimension depends only on the prescribed budget
constant. In particular the depth is allowed to grow with the dimension. -/
namespace Paper01.FareyHardParameters
open Filter NearAsymptotics

/-- Conditions consumed by the paired-board risk lemma. -/
structure Parameters (n D : ℕ) (C : ℝ) : Prop where
  thresholds : NearBoards.Thresholds (n/D) ((D-1)^2) (size (n/D) ((D-1)^2))
  fit : (D-1)^2 < n/D
  nonnegative : 0 ≤ NearExpectedRates.collision (n/D) ((D-1)^2)
  ratios : ∀ a < (D-1)^2,
    (((D-1)^2 : ℕ) : ℝ)/((n/D-(D-1)^2 : ℕ):ℝ) *
      (size (n/D) ((D-1)^2) (a+1):ℝ)/(size (n/D) ((D-1)^2) a:ℝ) ≤
      NearExpectedRates.collision (n/D) ((D-1)^2)
  cap : 2 * (⌈12*(C*n*(Real.log n)^3)⌉₊:ℝ) *
    NearExpectedRates.collision (n/D) ((D-1)^2) < 1/12

theorem uniform (C : ℝ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, 3 ≤ D →
      (D : ℝ)^2 ≤ Real.log n / (8 * Real.log (Real.log n)) →
      Parameters n D C := by
  let K := 12*C+1
  have kpos : 0 < K := by dsimp [K]; positivity
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [FareyLowerRate.uniform, lim.eventually_ge_atTop (24:ℝ),
    lim.eventually_gt_atTop (192*K), (Real.tendsto_log_atTop.comp lim).eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (1:ℕ)] with n hrates hx24 hxK hy hn
  intro D hD hsize
  let x := Real.log (n:ℝ)
  let r := (D-1)^2
  let N := n/D
  let E := Real.exp (-Real.log N / r)
  change 24 ≤ x at hx24
  change 192*K < x at hxK
  change 1 ≤ Real.log x at hy
  have xpos : 0 < x := by linarith
  have npos : 0 < (n:ℝ) := by exact_mod_cast hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have d3 : (3:ℝ) ≤ D := by exact_mod_cast hD
  have dp : 0 < (D:ℝ) := by linarith
  have rp : 0 < r := by dsimp [r]; exact Nat.pow_pos (by omega) (n:=2)
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast rp
  have dsq : (D:ℝ)^2 ≤ x := by
    change (D:ℝ)^2 ≤ x /(8*Real.log x) at hsize
    exact (le_mul_of_one_le_right (sq_nonneg (D:ℝ)) (by linarith : 1 ≤ 8*Real.log x)).trans
      ((le_div_iff₀ (by linarith : 0 < 8*Real.log x)).mp hsize)
  have dx : (D:ℝ) ≤ x := by nlinarith only [d3,dsq,sq_nonneg ((D:ℝ)-1)]
  have rx : (r:ℝ) ≤ x := by
    have re : (r:ℝ) = ((D:ℝ)-1)^2 := by simp [r, Nat.cast_sub (by omega : 1≤D)]
    rw [re]
    linarith only [dsq,d3]
  have scale : 2*x^2 ≤ n := by
    have h := Real.pow_div_factorial_le_exp x xpos.le 3
    norm_num [Nat.factorial, show Real.exp x = (n:ℝ) from Real.exp_log npos] at h
    nlinarith only [h, mul_nonneg (show 0 ≤ x-12 by linarith) (sq_nonneg x)]
  have span : 2*r ≤ N := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<D)).2
    exact_mod_cast (calc
      2*(r:ℝ)*D ≤ 2*x*x := by gcongr
      _ ≤ n := by linarith only [scale])
  have fit : r < N := by omega
  have Np : 0 < N := by omega
  have N1 : (1:ℝ) ≤ N := by exact_mod_cast Np
  have Nreal : 0 < (N:ℝ) := by linarith
  have span' : 2*(r:ℝ) ≤ N := by exact_mod_cast span
  have diff : 0 < (N:ℝ)-r := by linarith
  have floorCover : (n:ℝ) ≤ 4*(D:ℝ)*((N:ℝ)-r) := by
    have approx : (n:ℝ) < (D:ℝ)*((N:ℝ)+1) := by
      exact_mod_cast Nat.lt_mul_div_succ n (by omega : 0<D)
    have h4 : (N:ℝ)+1 ≤ 4*((N:ℝ)-r) := by linarith
    linarith only [approx, mul_le_mul_of_nonneg_left h4 dp.le]
  have rate := hrates D (by omega) hsize
  change (D:ℝ)*r*x^3*E ≤ 1/x^2 at rate
  have epos : 0 < E := Real.exp_pos _
  have ident : (N:ℝ)^(-(1/(r:ℝ))) = E := by
    rw [Real.rpow_def_of_pos Nreal]
    dsimp [E]
    congr 1
    ring
  have x3 : 1 ≤ x^3 := one_le_pow₀ (by linarith)
  have prod1 : 1 ≤ (D:ℝ)*r*x^3 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) r1) x3
  have esmall : 2*E < 1 := by
    have eb : E ≤ 1/x^2 := (le_mul_of_one_le_left epos.le prod1).trans rate
    have small : 1/x^2 < 1/2 := (div_lt_div_iff₀ (by positivity) (by norm_num)).2
      (by nlinarith only [hx24,sq_nonneg (x-1)])
    linarith
  have hnz : 0 ≤ (r:ℝ)/((N:ℝ)-r) := div_nonneg (Nat.cast_nonneg _) diff.le
  have col : NearExpectedRates.collision N r = 2*r/((N:ℝ)-r)*E := by
    rw [NearExpectedRates.collision,ident]
  refine ⟨⟨rp,fit.le,size_zero _ _,size_last _ _ rp,?_⟩,fit,?_,?_,?_⟩
  · intro a ha
    have rat := ratio Np rp ha
    rw [ident] at rat
    have den : 0 < (size N r a:ℝ) := by exact_mod_cast size_pos (r:=r) (a:=a) Np
    exact_mod_cast (div_lt_one den).mp (rat.trans_lt esmall)
  · change 0 ≤ NearExpectedRates.collision N r
    rw [col]
    positivity
  · intro a ha
    change (r:ℝ)/((N-r:ℕ):ℝ)*(size N r (a+1):ℝ)/(size N r a:ℝ) ≤
      NearExpectedRates.collision N r
    have rat := ratio Np rp ha
    rw [ident] at rat
    rw [Nat.cast_sub fit.le, mul_div_assoc, col]
    calc
      _ ≤ ((r:ℝ)/((N:ℝ)-r))*(2*E) := mul_le_mul_of_nonneg_left rat hnz
      _ = _ := by ring
  · change 2*(⌈12*(C*n*x^3)⌉₊:ℝ)*NearExpectedRates.collision N r < 1/12
    have work1 : 1 ≤ (n:ℝ)*x^3 := one_le_mul_of_one_le_of_one_le n1 x3
    have cap : (⌈12*(C*n*x^3)⌉₊:ℝ) ≤ K*(n:ℝ)*x^3 := by
      have h := Nat.ceil_lt_add_one (show 0 ≤ 12*(C*n*x^3) by positivity)
      dsimp [K]
      linarith only [work1,h]
    have small : 16*K / x^2 < 1/12 := by
      apply (div_lt_div_iff₀ (by positivity) (by norm_num)).2
      nlinarith only [hxK,hx24,sq_nonneg (x-1)]
    rw [col]
    calc
      _ ≤ 2*(K*(4*D*((N:ℝ)-r))*x^3)*(2*r/((N:ℝ)-r)*E) := by
        have bound : K*(n:ℝ)*x^3 ≤ K*(4*D*((N:ℝ)-r))*x^3 := by gcongr
        gcongr
        exact cap.trans bound
      _ = (16*K)*((D:ℝ)*r*x^3*E) := by field_simp; ring
      _ ≤ (16*K)*(1/x^2) := mul_le_mul_of_nonneg_left rate (by positivity)
      _ < _ := by simpa only [div_eq_mul_inv, one_mul] using small

#print axioms uniform
end Paper01.FareyHardParameters
