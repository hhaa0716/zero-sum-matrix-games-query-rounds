import M5Tuning

namespace Review.Fine
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Engine RoundBudget Filter
open scoped Classical
noncomputable section
variable {n J m K N T k : ℕ} {s e q g B H ρ α : ℝ}

namespace Data
variable (p : Data n T B H g)
include p

theorem ticket : 1 ≤ p.tune.c*bill n T B g := by
  have := p.tp
  have := p.bp
  have := p.gp
  have : 0 < (n:ℝ) := by linarith [p.nr]
  exact (div_mul_cancel₀ (1:ℝ) (by unfold bill;positivity : bill n T B g ≠ 0)).symm.le

theorem space : 1 ≤ p.tune.P*((slots n:ℝ)-H) := by
  have l : 0 < log n := by linarith [p.lp]
  have a : (n:ℝ) < ((slots n:ℝ)+1)*log n := (div_lt_iff₀ l).mp (Nat.lt_floor_add_one _)
  have np : 0 < (n:ℝ) := by linarith [p.nr]
  have c : 16*H*log n ≤ n := by
    linarith only [p.small,mul_le_mul_of_nonneg_right p.bn
      (by have : 0<H := by linarith [p.hp]
          positivity : 0 ≤ H*log n)]
  change 1 ≤ 4*log n/n*((slots n:ℝ)-H)
  rw [div_mul_eq_mul_div,le_div_iff₀ np]
  linarith [mul_le_mul_of_nonneg_right p.hp l.le]

theorem small_cost :
    B*(2*(n:ℝ)/(n:ℝ)^4) ≤ 2 ∧
    B*(2*p.tune.d) ≤ 16 ∧
    B*(p.tune.P*(⌈H⌉₊+2:ℝ)) ≤ 16 ∧
    B*(p.tune.high*T*H) ≤ 12288 := by
  have np : 0 < (n:ℝ) := by linarith [p.nr]
  have hp : 0 < H := by linarith [p.hp]
  have tp : 0 < (T:ℝ) := by linarith [p.tr]
  have gp := p.gp
  have bp := p.bp
  have l : 0 < log n := by linarith [p.lp]
  have z := p.small
  simp only [Tuning.high,tune,bill]
  refine ⟨?_,?_,?_,?_⟩
  · field_simp
    exact p.br.trans (le_self_pow₀ p.nr (by decide))
  · field_simp; norm_num
  · have a : (⌈H⌉₊:ℝ)+2 ≤ 4*H := by linarith [Nat.ceil_lt_add_one hp.le,p.hp]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right a (by positivity : 0≤B*log n),z]
  · field_simp
    linarith only [mul_le_mul_of_nonneg_right p.hcap.1 hp.le,
      mul_le_mul_of_nonneg_right p.gh np.le,z,mul_le_mul_of_nonneg_right
      (show 1≤B by linarith [p.bn]) (by positivity : 0 ≤ H*log n)]

theorem high_cost :
    B*T*(p.tune.c*Engine.stageCost n T (size n T) (slots n)) ≤ 8000 ∧
    B*T*(2*n*p.tune.low) ≤ 2048 ∧ B*T*(2*n*(p.tune.c*p.tune.m)) ≤ 4 ∧
    B*T*(2*(64/(p.tune.m:ℝ))) ≤ 128 := by
  have np : 0 < (n:ℝ) := by linarith [p.nr]
  have tp : 0 < (T:ℝ) := by linarith [p.tr]
  have gp := p.gp
  have bp := p.bp
  have j : 1 ≤ B := by linarith [p.bn]
  have b : 1 ≤ B*T := one_le_mul_of_one_le_of_one_le j p.tr
  have m : (⌈B*T⌉₊:ℝ) ≤ 2*(B*T) := by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ B*T)]
  have ml : B*T ≤ (⌈B*T⌉₊:ℝ) := Nat.le_ceil _
  have mp : 0 < (⌈B*T⌉₊:ℝ) := by linarith
  simp only [Tuning.low,tune,bill]
  refine ⟨?_,?_,?_,?_⟩
  · field_simp
    linarith only [p.charge,mul_le_mul_of_nonneg_right
      (one_le_mul_of_one_le_of_one_le j p.gh) (by positivity : 0 ≤ (n:ℝ)*T)]
  · field_simp; norm_num
  · field_simp
    linarith only [m,mul_le_mul_of_nonneg_right p.gh (by positivity : 0≤B*T)]
  · field_simp
    linarith

theorem pass_cost : B*T*(2*n*(p.tune.P*shrink p.tune.L)) ≤ 8 := by
  have wp : 0 < W n T := p.bp.trans_le p.wl
  have u : 2*log (W n T) ≤ 2*(B*height n T) := by
    have r : log (W n T) ≤ height n T := Nat.le_ceil _
    linarith [le_mul_of_one_le_left (p.logw.trans r) (show 1≤B by linarith [p.bn])]
  have z : (W n T)^2 ≤ exp (2*(B*height n T)) := by
    rw [← Real.log_le_log_iff (by positivity) (exp_pos _),Real.log_pow,log_exp]
    push_cast;exact u
  have np : 0 < (n:ℝ) := by linarith [p.nr]
  have l : 0 < log n := by linarith [p.lp]
  have a := mul_le_mul p.wl p.wlow (by positivity) wp.le
  simp only [tune,shrink,neg_mul,exp_neg]
  field_simp
  rw [show 2*(B*height n T)=B*2*height n T by ring] at z
  nlinarith only [a,z]

#print axioms pass_cost
#print axioms small_cost
#print axioms high_cost
end Data
end
end Review.Fine
