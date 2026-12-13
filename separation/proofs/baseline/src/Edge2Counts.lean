import Edge2Fair

namespace Edge2
open Finset
noncomputable section

theorem fairSimple (m n : ℕ) : fairError m n ≤ 2^m * (3/4:ℝ)^n := by
  have est : ∑ j ∈ Iic m, (n.choose j:ℝ) ≤ (2:ℝ)^m * (1/2+1:ℝ)^n := by
    rw [add_pow,mul_sum]
    let f (j : ℕ) := (n.choose j:ℝ)
    let g (j : ℕ) := (2:ℝ)^m * ((1/2:ℝ)^j * 1^(n-j) * (n.choose j:ℝ))
    change ∑ j ∈ Iic m, f j ≤ ∑ j ∈ range (n+1), g j
    have eq : ∑ j ∈ Iic m ∩ range (n+1), f j = ∑ j ∈ Iic m, f j := by
      apply sum_subset inter_subset_left
      intro j hj ho
      have ne : n < j := by
        simp only [mem_inter,hj,mem_range,true_and] at ho;omega
      simp [f,Nat.choose_eq_zero_of_lt ne]
    rw [← eq]
    have sub : Iic m ∩ range (n+1) ⊆ range (n+1) := inter_subset_right
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=g) sub (by intros;unfold g;positivity))
    apply sum_le_sum
    intro j hj
    have le : j ≤ m := mem_Iic.mp (mem_inter.mp hj).1
    unfold g f
    rw [one_pow,mul_one,one_div,inv_pow,← mul_assoc,← div_eq_mul_inv]
    exact le_mul_of_one_le_left (by positivity) ((one_le_div (by positivity)).mpr
      (pow_le_pow_right₀ (by norm_num) le))
  unfold fairError
  rw [Nat.cast_sum]
  exact (div_le_div_of_nonneg_right est (by positivity : 0 ≤ (2:ℝ)^n)).trans_eq
    (by rw [mul_div_assoc,← div_pow];norm_num)

theorem spreadSimple (n m : ℕ) {l : ℕ} (hl : 0 < l) (ε : ℝ) :
    spreadError n m l ε ≤ (3*((n:ℝ)+l)/l)^l * Real.exp (-(m:ℝ)*ε/8) := by
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  let a := (l:ℝ)/(n+l)
  have ha : 0 < a := by unfold a;positivity
  have one : a * ((n:ℝ)+l) = l := div_mul_cancel₀ _ (by positivity)
  have h1 : a^l * ((n+l).choose l:ℝ) ≤ (a+1)^(n+l) := by
    rw [add_pow]
    have e : l ∈ range (n+l+1) := mem_range.mpr (by omega)
    have p (j : ℕ) (_ : j ∈ range (n+l+1)) :
        0 ≤ a^j * 1^(n+l-j) * ((n+l).choose j:ℝ) := by positivity
    simpa only [one_pow,mul_one] using single_le_sum p e
  have h2 : (a+1)^(n+l) ≤ (3:ℝ)^l := by
    apply (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp a) _).trans
    rw [← Real.exp_nat_mul,Nat.cast_add,mul_comm,one]
    have hh : (l:ℝ) = l*(1:ℝ) := by ring
    rw [hh,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have e : ((n+l-1).choose l:ℝ) ≤ ((n+l).choose l:ℝ) := by
    exact_mod_cast Nat.choose_le_choose l (Nat.sub_le _ _)
  apply e.trans
  have hr : ((n+l).choose l:ℝ) ≤ 3^l/a^l :=
    (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm];exact h1.trans h2)
  apply hr.trans_eq
  rw [← div_pow]
  congr 1
  unfold a;field_simp

#print axioms fairSimple
#print axioms spreadSimple
end
end Edge2
