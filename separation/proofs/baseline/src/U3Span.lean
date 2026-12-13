import Z3Data
import E3Growth

namespace Thin
open Real Filter
noncomputable section
variable {s : ℝ} {n : ℕ}

theorem logRoom {x : ℝ} (hx : (10:ℝ)^12 ≤ x) :
    2097152*x ≤ exp (x/10) := by
  have xp : 0 < x := by linarith
  have le : x/20 ≤ exp (x/20) := by linarith [Real.add_one_le_exp (x/20)]
  have e := pow_le_pow_left₀ (by positivity) le 2
  rw [sq (exp _),← Real.exp_add,show x/20+x/20=x/10 by ring] at e
  nlinarith

theorem trim {x : ℝ} (hx : (10:ℝ)^12 ≤ x) (hs : exp (-x/100) ≤ s) :
    2097152*(x/s^2) ≤ exp (x/8) ∧ x/s^2 ≤ exp x*s^2 := by
  have xp : 0 < x := by linarith
  have sp := (exp_pos _).trans_le hs
  have ss := pow_le_pow_left₀ (exp_pos _).le hs 2
  rw [sq (exp _),← exp_add,show -x/100 + -x/100= -(x/50) by ring] at ss
  have le : 2097152*(x/s^2) ≤ exp (x/8) := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    apply (logRoom hx).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left ss (exp_pos _).le)
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  refine ⟨le,?_⟩
  have h : x/s^2 ≤ exp (x/8) := by linarith [show 0 ≤ x/s^2 by positivity]
  apply h.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left ss (exp_pos _).le)
  rw [← exp_add,Real.exp_le_exp]
  linarith

theorem planSpan (hn : 0 < (n:ℝ)) (hl : (10:ℝ)^12 ≤ log n) (hs : 0 < s) (hs' : s < 1)
    (h : (n:ℝ)^(-(1:ℝ)/100) ≤ s) :
    ∃ M : ℕ, 4096 ≤ (M:ℝ) ∧ 4*log n ≤ M ∧
      1048576*log n ≤ M*s^2 ∧ (M:ℝ)^6 ≤ n ∧ (M:ℝ) ≤ n ∧
      log M ≤ 2*log (1+RangeProof.D n s) := by
  rw [Real.rpow_def_of_pos hn,show log n * (-(1:ℝ)/100) = -log n/100 by ring] at h
  obtain ⟨h1,h2⟩ := trim hl h
  rw [Real.exp_log hn] at h2
  let B := log n/s^2
  let M := ⌈1048576*B⌉₊
  have big : log n ≤ B := by
    unfold B
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right (by linarith) (by nlinarith)
  have lo : 1048576*B ≤ M := Nat.le_ceil _
  have hi : (M:ℝ) ≤ 2097152*B := by
    have e : (M:ℝ) < 1048576*B+1 := Nat.ceil_lt_add_one (by
      have bp : 0 < B := by linarith
      positivity)
    linarith
  have hM := hi.trans h1
  have pw : (M:ℝ)^6 ≤ n := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hM 6).trans
    rw [← exp_nat_mul]
    refine (exp_le_exp.mpr ?_).trans_eq (exp_log hn)
    push_cast;linarith
  have mn : (M:ℝ) ≤ n := hM.trans ((exp_le_exp.mpr
    (show log n/8 ≤ log n by linarith)).trans_eq (exp_log hn))
  refine ⟨M,by linarith,by linarith,?_,pw,mn,?_⟩
  · unfold B at lo
    rwa [← mul_div_assoc,div_le_iff₀ (by positivity)] at lo
  have e : RangeProof.D n s = B := min_eq_right h2
  rw [e]
  have mp : 0 < (M:ℝ) := by linarith
  have high : (M:ℝ) ≤ (1+B)^2 := by nlinarith
  have b := Real.log_le_log mp high
  rwa [log_pow,Nat.cast_ofNat] at b
#print axioms planSpan
end
end Thin