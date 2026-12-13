import V2Nodes
namespace Pri
open Real Finset
noncomputable section

theorem c32 : (32:ℝ) ≤ exp 8000 := by linarith [add_one_le_exp 8000]

theorem base_factor {a t : ℝ} (ha : -16 ≤ a ∧ a ≤ -8) (ht : 32 ≤ |t|) :
    |t|/32 ≤ |1 - t / a| := by
  have hj : |a| ≤ 16 := abs_le.mpr ⟨ha.1,by linarith [ha.2]⟩
  have ht' : |t|/16 ≤ |t/a| := by
    rw [abs_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (abs_pos.mpr (by linarith [ha.2])) hj
  rw [abs_sub_comm]
  exact le_trans (by rw [abs_one]; linarith : |t|/32 ≤ |t/a| - |(1:ℝ)|)
    (abs_sub_abs_le_abs_sub _ _)

theorem grow {D : ℝ} (hD : 10^6 ≤ D) {d : ℕ} (hd : D/1000 ≤ (d:ℝ))
    (a : Fin (d+1) → ℝ) (ha : ∀ i, -16 ≤ a i ∧ a i ≤ -8)
    {t : ℝ} (ht : exp 8000 ≤ |t|) :
    |t|^12 * exp (7*D) ≤ |∏ i, (1 - t / a i)| := by
  have e : (32:ℝ) ≤ exp 100 := by linarith [add_one_le_exp 100]
  have g : exp 7900 ≤ |t|/32 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<32)).mpr
    refine (mul_le_mul_of_nonneg_left e (exp_pos _).le).trans ?_
    rw [← exp_add,show (7900:ℝ)+100=8000 by norm_num]
    exact ht
  have q : (11:ℝ) ≤ d := by linarith
  have dc : 11 ≤ d := by exact_mod_cast q
  have b : (32:ℝ)^12 * exp (7*D) ≤ (|t|/32)^(d-11) := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 32) e 12)
      (exp_pos _).le).trans ?_
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le g (d-11))
    rw [← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp,Nat.cast_sub dc]
    norm_num
    linarith
  rw [Finset.abs_prod]
  calc
    _ = (|t|/32)^12 * (32^12 * exp (7*D)) := by rw [div_pow];field_simp
    _ ≤ (|t|/32)^12 * (|t|/32)^(d-11) := mul_le_mul_of_nonneg_left b (by positivity)
    _ = (|t|/32)^(d+1) := by rw [← pow_add,show 12+(d-11)=d+1 by omega]
    _ = ∏ _i : Fin (d+1), |t|/32 := by simp [div_pow]
    _ ≤ _ := prod_le_prod (fun _ _ => by positivity) (fun i _ => base_factor (ha i) (c32.trans ht))

theorem tail {D : ℝ} (hD : 10^6 ≤ D) {d : ℕ} (hd : D/1000 ≤ (d:ℝ)) {ι : Type} [Fintype ι]
    (b w : ι → ℝ) (a : Fin (d+1) → ℝ) (ha : ∀ i, -16 ≤ a i ∧ a i ≤ -8)
    (hb : ∀ j, exp 8000 ≤ |b j|) (hw : (∑ j, |w j|) ≤ exp (D/1000)) :
    (∑ j, |w j / ∏ i, (1 - b j / a i)| * |b j|^12) ≤ exp (-6*D) := by
  calc
    _ ≤ ∑ j, |w j| / exp (7*D) := by
      refine sum_le_sum fun j _ => ?_
      have h := grow hD hd a ha (hb j)
      have t := (exp_pos _).trans_le (hb j)
      rw [abs_div,div_mul_eq_mul_div,div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h) (exp_pos _),
        mul_assoc]
      exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ ≤ exp (D/1000) / exp (7*D) := by
      simp only [div_eq_mul_inv,←sum_mul]
      exact mul_le_mul_of_nonneg_right hw (by positivity)
    _ ≤ _ := by rw [← exp_sub,exp_le_exp]; linarith

#print axioms tail
end
end Pri
