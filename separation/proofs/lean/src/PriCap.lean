import PriNear
namespace Pri
open Polynomial Finset Real
noncomputable section

private theorem small_exp {D : ℝ} {d : ℕ}
    (hd : (d:ℝ) ≤ D/1000+1) (hD : 10^6 ≤ D) :
    (1 + exp (D/1000)) * exp (2*(d:ℝ)) + 1 ≤ exp (D/10) := by
  let x := D/1000 + 2*(d:ℝ)
  have h₁ : exp (2*(d:ℝ)) ≤ exp x := exp_le_exp.mpr (by unfold x; linarith)
  have h₂ : 1 ≤ exp x := one_le_exp (by unfold x; linarith [Nat.cast_nonneg (α:=ℝ) d])
  have h₃ : 3 ≤ exp (D/10 - x) :=
    le_trans (by unfold x; linarith) (add_one_le_exp (D/10 - x))
  rw [add_mul, one_mul, ←exp_add]
  calc
    _ ≤ 3 * exp x := by change exp _ + exp x + 1 ≤ _; linarith
    _ ≤ exp (D/10-x) * exp x := mul_le_mul_of_nonneg_right h₃ (exp_pos _).le
    _ = _ := by rw [←exp_add,sub_add_cancel]

theorem inner_cap {D : ℝ} {d : ℕ} {ι : Type} [Fintype ι]
    (a : Fin (d+1) → ℝ) (ha : Function.Injective a) (hs : ∀ i,-16 ≤ a i ∧ a i ≤ -8)
    (ht : (∑ i, |(Lagrange.basis univ a i).eval 0|) ≤ exp (2*(d:ℝ)))
    (b w : ι → ℝ) (hb : ∀ j, 32 ≤ |b j|) (hw : (∑ j, |w j|) ≤ exp (D/1000))
    (hd : (d:ℝ) ≤ D/1000+1) (hD : 10^6 ≤ D) :
    (∑ i, |(Lagrange.basis univ a i).eval 0 - ∑ j, (w j / ∏ k, (1 - b j / a k)) *
      (Lagrange.basis univ a i).eval (b j)|) + 1 ≤ exp (D/10) := by
  refine le_trans ?_ (small_exp hd hD)
  apply add_le_add_left
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 1 + exp (D/1000)))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  let li : ℝ → ℝ := fun t => (Lagrange.basis univ a i).eval t
  let p := fun j => ∏ k, (1 - b j / a k)
  have h (j : ι) : |w j / p j * li (b j)| ≤ |w j| * |li 0| := by
    rw [div_mul_eq_mul_div, mul_div_assoc,abs_mul]
    exact mul_le_mul_of_nonneg_left (lagrange_div a ha hs i _ (hb j)) (abs_nonneg _)
  calc
    _ ≤ |li 0| + |∑ j, w j / p j * li (b j)| := abs_sub _ _
    _ ≤ |li 0| + ∑ j, |w j| * |li 0| :=
      add_le_add_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => h j)) _
    _ ≤ (1 + exp (D/1000)) * |li 0| := by
      rw [←sum_mul, add_mul, one_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hw (abs_nonneg _)) _

#print axioms inner_cap
end
end Pri

