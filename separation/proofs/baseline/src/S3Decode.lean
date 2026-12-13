import Z3Data

namespace Thin
open Finset Batch2 BinaryReduction.FrontTwoBatch Paper01.Upper.IntervalSolver
noncomputable section
variable {n M : ℕ} [NeZero n] {s : ℝ}

omit [NeZero n] in
theorem duration_pos (P : Param n M s) : 0 < (M:ℝ) := by linarith [P.m]

def empirical (P : Param n M s) (g : ℕ → Fin n) : Mix (Fin n) :=
  Batch2.push (fun t : Fin M => g t) ⟨fun _ => (M:ℝ)⁻¹,by
    have m := duration_pos P
    refine ⟨fun _ => by positivity,?_⟩
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ m.ne']⟩

omit [NeZero n] in
theorem empirical_mean (P : Param n M s) (g : ℕ → Fin n) (l : Fin n → ℝ) :
    mean (empirical P g) l = (∑ t ∈ range M, l (g t)) / M := by
  unfold empirical
  rw [push_mean]
  simp only [E,← mul_sum,← Fin.sum_univ_eq_sum_range,div_eq_inv_mul]

def decode (P : Param n M s) (f : ℕ → Cell n) (v : ℝ) : Answer n :=
  ⟨(v-(6*P.H+4))/M,(v+(6*P.H+4))/M,
    empirical P (fun t => (f t).1),empirical P (fun t => (f t).2)⟩

omit [NeZero n] in
theorem decode_ok (P : Param n M s) (f : ℕ → Cell n) (v : ℝ) (A : Board n)
    (r : ∀ i, (∑ t ∈ range M, realGame A i (f t).2) - v ≤ 6*P.H+4)
    (c : ∀ j, v - (∑ t ∈ range M, realGame A (f t).1 j) ≤ 6*P.H+4) :
    sound (realGame A) (decode P f v) ∧ width (decode P f v) ≤ s/2 := by
  have m := duration_pos P
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j
    dsimp only [decode]
    rw [empirical_mean]
    exact div_le_div_of_nonneg_right (by linarith [c j]) m.le
  · intro i
    dsimp only [decode]
    rw [empirical_mean]
    exact div_le_div_of_nonneg_right (by linarith [r i]) m.le
  · dsimp only [width,decode]
    rw [← sub_div,div_le_iff₀ m]
    linarith [P.goal]

#print axioms empirical_mean
#print axioms decode_ok
end
end Thin
