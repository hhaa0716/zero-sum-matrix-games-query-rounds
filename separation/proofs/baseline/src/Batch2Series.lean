import Batch2Tests

namespace Batch2
open Finset Real
open scoped Classical
noncomputable section

/-- A finite dyadic covering, including the case of an empty list of scales. -/
theorem dyadic (J : ℕ) {H u : ℝ} (H0 : 0 < H) (u1 : u ≤ 2^J*H) :
    max u 0 ≤ H + ∑ j ∈ range J, (2^j*H) * (if u ≥ 2^j*H then (1:ℝ) else 0) := by
  have step (j : ℕ) :
      min (max u 0) (2^j*H) ≤ H + ∑ i ∈ range j, (2^i*H) * (if u ≥ 2^i*H then (1:ℝ) else 0) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ,← add_assoc,pow_succ]
      have hp : 0 < 2^j*H := by positivity
      split
      · rename_i h
        rw [min_eq_right (h.trans (le_max_left _ _))] at ih
        rw [mul_one]
        apply (min_le_right _ _).trans
        linarith
      · rename_i h
        rw [mul_zero,add_zero]
        rw [min_eq_left (max_le (le_of_not_ge h) hp.le)] at ih
        exact (min_le_left _ _).trans ih
  have m := step J
  rwa [min_eq_left (max_le u1 (by positivity))] at m

def remainder (j : ℕ) := (2*(j:ℝ)^2+8*j+12)/2^j

theorem series1 (J : ℕ) : (∑ j ∈ range J, ((j:ℝ)+1)^2/2^j) ≤ 12 := by
  have hh (j : ℕ) : ((j:ℝ)+1)^2/2^j = remainder j - remainder (j+1) := by
    unfold remainder
    rw [Nat.cast_succ,pow_succ]
    field_simp
    ring
  simp only [hh]
  rw [sum_range_sub']
  have h : 0 ≤ remainder J := by unfold remainder;positivity
  have e : remainder 0 = 12 := by norm_num [remainder]
  linarith

theorem series2 (J : ℕ) :
    (∑ j ∈ range J, (2:ℝ)^j * exp (-4*(j+1:ℝ))) ≤ 1/2 := by
  let rem (j : ℕ) := 1/(2*2^j:ℝ)
  have hh (j : ℕ) : (2:ℝ)^j * exp (-4*(j+1:ℝ)) ≤ rem j - rem (j+1) := by
    have hn : exp (-4) ≤ 1/4 := by
      rw [Real.exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 4])
    rw [mul_comm (-4:ℝ), ← Nat.cast_succ,Real.exp_nat_mul]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le hn (j+1))
      (by positivity : (0:ℝ) ≤ 2^j)).trans_eq ?_
    unfold rem
    rw [show (4:ℝ) = 2^2 by norm_num,div_pow,one_pow,pow_succ (2:ℝ) j, pow_succ (2^2:ℝ) j,
      ← pow_mul,mul_comm 2 j,pow_mul]
    field_simp
    ring
  apply (sum_le_sum (s:=range J) (fun j _ => hh j)).trans
  rw [sum_range_sub']
  exact (sub_le_self _ (by unfold rem; positivity)).trans_eq (by norm_num [rem])

theorem scale_sum (J : ℕ) {T H L : ℝ} (T0 : 0 < T) (H0 : 0 < H) (hl : T*H^2 = L) :
    T*H + ∑ j ∈ range J, 2^j*H*(80*(j+1:ℝ)^2*L / (2^j*H)^2 +
      2*T*exp (-4*(j+1:ℝ))) ≤ 962*(T*H) := by
  have id (j : ℕ) : 2^j*H*(80*(j+1:ℝ)^2*L / (2^j*H)^2 + 2*T*exp (-4*(j+1:ℝ))) =
      (80*(T*H))*(((j:ℝ)+1)^2/2^j) + (2*(T*H))*(2^j*exp (-4*(j+1:ℝ))) := by
    rw [← hl]
    field_simp
  simp only [id,sum_add_distrib,← mul_sum]
  nlinarith only [mul_le_mul_of_nonneg_left (series1 J) (show 0 ≤ T*H by positivity),
    mul_le_mul_of_nonneg_left (series2 J) (show 0 ≤ T*H by positivity)]

#print axioms dyadic
#print axioms scale_sum
end
end Batch2

