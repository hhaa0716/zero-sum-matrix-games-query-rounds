import J5Finite

namespace Matched.Center
open Real MeasureTheory Finset
noncomputable section
variable {n l : ℕ} {s θ D : ℝ}

theorem multisetTilt (hs : 0 < s) (hs1 : s ≤ 1)
    (hD : D = log (2+n*s^2)) (big : 1 ≤ D)
    (mark : 1000000*D ≤ (n:ℝ)*θ*s^2) :
    ∃ l : ℕ, 0 < l ∧ 96 ≤ (l:ℝ)*s^2 ∧
      exp (n*θ/512) * (((n+l-1).choose l:ℝ) * exp (-(n*θ*(1/4)^2/16))) ≤ 1/100 := by
  let l := ⌈96/s^2⌉₊
  have low : 96 ≤ (l:ℝ)*s^2 :=
    (div_le_iff₀ (by positivity : 0 < s^2)).mp (Nat.le_ceil _)
  have high : (l:ℝ)*s^2 ≤ 97 := by
    have e : (l:ℝ) < 96/s^2+1 := Nat.ceil_lt_add_one (by positivity)
    have e' := (lt_div_iff₀ (by positivity : 0 < s^2)).mp
      (show (l:ℝ)-1 < 96/s^2 by linarith)
    nlinarith
  have hl : 0 < l := Nat.ceil_pos.mpr (by positivity)
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  let a := 3*((n:ℝ)+l)/l
  have ha : 0 < a := by unfold a; positivity
  have ratio : a ≤ 3*((n:ℝ)*s^2+1) := by
    apply (div_le_iff₀ hl').mpr
    nlinarith only [mul_le_mul_of_nonneg_left
      (show 1 ≤ (l:ℝ)*s^2 by linarith) (Nat.cast_nonneg n)]
  have le : log a ≤ 2*D := by
    have h : a ≤ (2+n*s^2)^2 := by nlinarith [show 0 ≤ (n:ℝ)*s^2 by positivity]
    have z := log_le_log ha h
    rw [log_pow,← hD] at z;norm_num at z;exact z
  have e : n*θ/512 + ((l:ℝ)*log a + (-(n:ℝ)*(θ/32)/8)) ≤ -100 := by
    apply le_of_mul_le_mul_right _ (show 0 < s^2 by positivity)
    linarith only [mul_le_mul_of_nonneg_left le (show 0 ≤ (l:ℝ)*s^2 by positivity),
      mul_le_mul_of_nonneg_right high (show 0 ≤ D by linarith), mark,big,
      show s^2 ≤ 1 by nlinarith]
  refine ⟨l,hl,low,?_⟩
  rw [show -(n*θ*(1/4)^2/16) = -(n:ℝ)*(θ/32)/8 by ring]
  refine (mul_le_mul_of_nonneg_left (Edge2.spreadSimple n n hl (θ/32)) (exp_pos _).le).trans ?_
  change exp (n*θ/512) * (a^l * _) ≤ _
  have eq : a^l = exp (l*log a) := by rw [exp_nat_mul,exp_log ha]
  rw [eq,← exp_add,← exp_add]
  refine (exp_le_exp.mpr e).trans ?_
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 100])

theorem coarseTilt {W : ℝ} (hs : 0<s) (hs1 : s ≤ 1)
    (wide : 10^16 ≤ (n:ℝ)*s^2) (mark : 1000000 ≤ (n:ℝ)*θ*s^2)
    (h : (n*θ/512)*W ≤ 2*n*θ*(n*(4*s^2/(n*s^2)^4))+1/100) : W ≤ 1/100 := by
  let x := (n:ℝ)*s^2
  have hx : 0 < x := by unfold x;linarith
  have hk : 1000000 ≤ (n:ℝ)*θ := by
    have hi : 0 < (n:ℝ)*θ := pos_of_mul_pos_left (by linarith : 0 < (n:ℝ)*θ*s^2) (sq_nonneg _)
    exact mark.trans (mul_le_of_le_one_right hi.le (by nlinarith))
  have low : (100:ℝ)^3 ≤ x^3 := pow_le_pow_left₀ (by norm_num) (by unfold x;linarith) _
  have e : (n:ℝ)*(4*s^2/(n*s^2)^4) = 4/x^3 := by
    rw [← mul_div_assoc,show (n:ℝ)*(4*s^2) = 4*x by unfold x;ring]
    change 4*x/x^4 = _
    field_simp
  have hlow := (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) (by norm_num) low)
  have hp : 0 < (n:ℝ)*θ/512 := by linarith
  apply le_of_mul_le_mul_left _ hp
  rw [e] at h
  linarith only [h,mul_le_mul_of_nonneg_left hlow (by linarith : 0 ≤ (n:ℝ)*θ),hk]

#print axioms coarseTilt
#print axioms multisetTilt
end
end Matched.Center
