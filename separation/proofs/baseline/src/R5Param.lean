import R5GridBudget
import R5Path
import R5TheoremC

namespace RoundBudget
open Real MeasureTheory Paper01 Paper01.FirstReadNormalForm BinaryReduction.WholeWindow
open scoped Classical
noncomputable section
variable {n R h L m : ℕ} {s p q a : ℝ} {D : InputClass} {task : Task}
open Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel Filter
variable {Q C : ℝ}

open FrontUpperSetup

def alpha (n : ℕ) (q : ℝ) := log q / log n

theorem depth_pos (qq : q ≤ n) : 1 ≤ (depth n q:ℝ) := by
  have h := star_mono qq
  exact_mod_cast (show 1 ≤ depth n q by unfold depth;omega)

theorem exponent_budget (hn : 1200 ≤ log (n:ℝ)) (hn6 : 6 < (n:ℝ)) (qp : 0<q)
    (hb : 64*s ≤ alpha n q) (hs : 2*log (log n)/log n ≤ s) :
    (n:ℝ)^(alpha n q/4) * (log n)^16 ≤ q := by
  have np : 0<(n:ℝ) := by linarith
  have xp : 0 < log (n:ℝ) := by linarith
  have e : alpha n q * log n = log q := div_mul_cancel₀ _ xp.ne'
  rw [← log_le_log_iff (by positivity) qp,log_mul (by positivity) (by positivity),log_pow,
    log_rpow np]
  push_cast
  have ell : 1 ≤ log (log (n:ℝ)) := (le_log_iff_exp_le xp).mpr (by linarith [exp_one_lt_d9])
  linarith only [(div_le_iff₀ xp).mp hs,e,mul_le_mul_of_nonneg_right hb xp.le,ell]

theorem large_grid [NeZero n] (D : InputClass) (t : Task)
    (hn : (10:ℝ)^20 ≤ log (n:ℝ)) (he : 300 ≤ log (log n)) (hn6 : 6 < (n:ℝ))
    (hs : 2*log (log n)/log n ≤ s) (hs1 : s≤1)
    (qp : 0<q) (qq : q ≤ n) (hb : 64*s ≤ alpha n q) :
    ∃ R, Path n D t s R (n*q) ∧
      (R:ℝ) ≤ 1548*((depth n q:ℝ)/exponentCost n s q) := by
  have h1200 : 1200 ≤ log (n:ℝ) := by linarith
  obtain ⟨sp,sN,_⟩ := base_conditions h1200 hs
  have xp : 0 < log (n:ℝ) := by linarith
  have a1 : alpha n q ≤ 1 := (div_le_iff₀ xp).mpr (by simpa using log_le_log qp qq)
  let b := alpha n q/4
  have bp : 0<b := by unfold b;linarith
  have b1 : b≤1/2 := by unfold b;linarith
  have sb : s≤b := by unfold b;linarith
  have e := paid_budget hn he hn6 sp hs1 sN sb (by linarith)
  have run := grid_path (n:=n) D t b s bp b1 sp
  refine ⟨_,run.mono (e.trans (mul_le_mul_of_nonneg_left
    (exponent_budget h1200 hn6 qp hb hs) (Nat.cast_nonneg _))),?_⟩
  have id : exponentCost n s q = 2*√(b*s) := by
    change √(s*max s (alpha n q)) = _
    rw [max_eq_right (by linarith : s ≤ alpha n q),
      show s*alpha n q = 2^2*(b*s) by unfold b;ring,
      Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  apply (FrontGridRate.rounds_le bp (by linarith) sp hs1).trans
  rw [id,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (depth_pos qq) (Real.sqrt_nonneg (b*s))]

theorem moderate_scale (sp : 0<s) (_qq : q ≤ n) (ha : alpha n q ≤ 64*s)
    (_hp : 0<C) (hR : (R:ℝ) ≤ C*(depth n q:ℝ)/s) :
    (R:ℝ) ≤ 8*C*((depth n q:ℝ)/exponentCost n s q) := by
  have h : exponentCost n s q ≤ 8*s := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have m : max s (log q/log n) ≤ 64*s := max_le (by linarith) ha
    linarith only [mul_le_mul_of_nonneg_left m sp.le]
  have ep : 0 < exponentCost n s q :=
    Real.sqrt_pos.mpr (mul_pos sp (sp.trans_le (le_max_left ..)))
  rw [←mul_div_assoc,le_div_iff₀ ep]
  linarith only [(le_div_iff₀ sp).mp hR,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) R)]

theorem near_grid [NeZero n] (D : InputClass) (t : Task)
    (e : ∃ R : ℕ, Complexity.Exact n D s R ((10:ℝ)^17*RangeProof.F n s) ∧
      (R:ℝ) ≤ (10:ℝ)^10/s)
    (sp : 0<s) (qq : q ≤ n) (ha : alpha n q ≤ 64*s)
    (suff : (10:ℝ)^17*(RangeProof.F n s/n) ≤ q) :
    ∃ R, Path n D t s R (n*q) ∧
      (R:ℝ) ≤ 8*(10:ℝ)^10*((depth n q:ℝ)/exponentCost n s q) := by
  have np : 0<(n:ℝ) := by exact_mod_cast NeZero.pos n
  obtain ⟨R,run,rd⟩ := e
  rw [←mul_div_assoc,div_le_iff₀ np,mul_comm q] at suff
  refine ⟨R,(full_path run t).mono suff,?_⟩
  apply moderate_scale sp qq ha (by norm_num : (0:ℝ)<10^10)
  exact rd.trans (div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (by norm_num) (depth_pos qq)) sp.le)

#print axioms exponent_budget
#print axioms large_grid
#print axioms near_grid

end
end RoundBudget

