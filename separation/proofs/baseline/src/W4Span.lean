import U3Choice
import W4Data
import E3Growth

namespace Thin
open Real Filter
noncomputable section
variable {s : ℝ} {n : ℕ}

theorem blockLogRoom {x : ℝ} (hx : (10:ℝ)^12 ≤ x) :
    2097152*x ≤ exp (x/40) := by
  have xp : 0 < x := by linarith
  have le : x/80 ≤ exp (x/80) := by linarith [Real.add_one_le_exp (x/80)]
  have e := pow_le_pow_left₀ (by positivity) le 2
  rw [sq (exp _),← Real.exp_add,show x/80+x/80=x/40 by ring] at e
  nlinarith

theorem blockTrim {x : ℝ} (hx : (10:ℝ)^12 ≤ x) (hs : exp (-x/1000) ≤ s) :
    2097152*(x/s^2) ≤ exp (x/32) ∧ x/s^2 ≤ exp x*s^2 := by
  have xp : 0 < x := by linarith
  have sp := (exp_pos _).trans_le hs
  have ss := pow_le_pow_left₀ (exp_pos _).le hs 2
  rw [sq (exp _),← exp_add,show -x/1000 + -x/1000= -(x/500) by ring] at ss
  have le : 2097152*(x/s^2) ≤ exp (x/32) := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    apply (blockLogRoom hx).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left ss (exp_pos _).le)
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  refine ⟨le,?_⟩
  have h : x/s^2 ≤ exp (x/32) := by linarith [show 0 ≤ x/s^2 by positivity]
  apply h.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left ss (exp_pos _).le)
  rw [← exp_add,Real.exp_le_exp]
  linarith

theorem blockSpan (hn : 0 < (n:ℝ)) (hl : (10:ℝ)^12 ≤ log n) (hs : 0 < s) (hs' : s < 1)
    (h : (n:ℝ)^(-(1:ℝ)/1000) ≤ s) :
    ∃ M : ℕ, 4096 ≤ (M:ℝ) ∧ 4*log n ≤ M ∧
      1048576*log n ≤ M*s^2 ∧ (M:ℝ)^6 ≤ n ∧ (M:ℝ) ≤ n ∧
      log M ≤ 2*log (1+RangeProof.D n s) ∧ (M:ℝ) ≤ exp (log n/32) ∧
      (M:ℝ) ≤ 2097152 * (log n / s^2) := by
  rw [Real.rpow_def_of_pos hn,show log n * (-(1:ℝ)/1000) = -log n/1000 by ring] at h
  obtain ⟨h1,h2⟩ := blockTrim hl h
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
    (show log n/32 ≤ log n by linarith)).trans_eq (exp_log hn))
  refine ⟨M,by linarith,by linarith,?_,pw,mn,?_,hM,hi⟩
  · unfold B at lo
    rwa [← mul_div_assoc,div_le_iff₀ (by positivity)] at lo
  have e : RangeProof.D n s = B := min_eq_right h2
  rw [e]
  have mp : 0 < (M:ℝ) := by linarith
  have high : (M:ℝ) ≤ (1+B)^2 := by nlinarith
  have b := Real.log_le_log mp high
  rwa [log_pow,Nat.cast_ofNat] at b
theorem blockStart (hn : 0 < (n:ℝ)) (hl : (10:ℝ)^12 ≤ log n) (hs : 0 < s) (hs' : s < 1)
    (h : (n:ℝ)^(-(1:ℝ)/1000) ≤ s) :
    ∃ (M : ℕ) (P : Param n M s), P.η = s/512 ∧ (M:ℝ) ≤ exp (log n/32) ∧
      (M:ℝ) ≤ 2097152 * (log n / s^2) ∧ charge P ≤ (8589934592:ℝ) * RangeProof.F n s := by
  obtain ⟨M,hm,lg,mm,size,mn,le,cap,high⟩ := blockSpan hn hl hs hs' h
  obtain ⟨p,L,hp,pu,pm,can,lo,hi,eq⟩ := coverage hm hs hs' mm mn
  have hu : p*s/512 ≤ p/4 := by nlinarith
  have goal : 4*(6*(s*M/32)+4) ≤ s*M := by
    have e : (M:ℝ)*s^2 ≤ M*s := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    linarith
  let P : Param n M s := ⟨p,s/512,p*s/512,s*M/32,L,hp,pu,pm,by positivity,by linarith,
    by positivity,hu,by positivity,can,lo,hi,hm,lg,size,
    expWeight hn hm mm mn,expError hm hp eq,goal⟩
  refine ⟨M,P,rfl,cap,high,?_⟩
  change 4096*n*p*M ≤ 8589934592 * ((n:ℝ)/s^2 * log (1+RangeProof.D n s))
  field_simp
  linarith only [le,eq,mul_le_mul_of_nonneg_left le hn.le,
    congrArg (fun t => t*(n:ℝ)) eq]

#print axioms blockStart
end
end Thin
