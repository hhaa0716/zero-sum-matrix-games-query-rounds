import T4Dual

namespace Bandit
open Batch2 Real Finset
noncomputable section
variable {n : ℕ} [NeZero n]

def inc (z : V n) (i : Fin n) (v : ℝ) : V n := fun j => z j + if i=j then v else 0

omit [NeZero n] in
theorem moved (p z : V n) (i : Fin n) (v : ℝ) :
    E p (inc z i v) = E p z + p i*v := by
  simp [E,inc,mul_add,sum_add_distrib,mul_ite]

def w (z : V n) (i : Fin n) := (z i+root z)⁻¹
theorem wx (z : V n) (i : Fin n) : x z i = (w z i)^2 := rfl
theorem wp (z : V n) (i : Fin n) : 0 < w z i := inv_pos.mpr (pos z i)

theorem drift (z : V n) (i : Fin n) {v : ℝ} (hv : 0 ≤ v) :
    phi z + x z i * v - w z i ^ 3 * v^2 ≤ phi (inc z i v) := by
  have h (j : Fin n) : 0 < inc z i v j + root z := by
    unfold inc;split <;> linarith [pos z j]
  apply le_trans _ (optimal _ _ h)
  have b (j : Fin n) : (inc z i v j+root z)⁻¹ ≤ (z j+root z)⁻¹ +
      if i=j then w z i ^ 3 * v^2 - x z i * v else 0 := by
    by_cases e : i=j
    · subst j
      rw [if_pos rfl,wx,show inc z i v i+root z=z i+root z+v by simp [inc];ring]
      have hu := pos z i
      have h1 : 0 < z i+root z+v := by linarith
      unfold w
      field_simp
      nlinarith [show 0 ≤ v^3 by positivity]
    · simp [inc,e]
  have a := sum_le_sum (s:=univ) (fun j _ => b j)
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true] at a
  unfold phi dual
  linarith

def r (z : V n) : V n := fun i => (x z i + (n:ℝ)⁻¹)/2
theorem np (n : ℕ) [NeZero n] : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
theorem rp (z : V n) (i : Fin n) : 0 < r z i := by
  have p := (px z).1 i;have h := np n;unfold r;positivity
theorem pr (z : V n) : Prob (r z) := by
  refine ⟨fun i => (rp z i).le,?_⟩
  simp [r,div_eq_mul_inv,← sum_mul,sum_add_distrib,(px z).2]; norm_num
theorem ws (z : V n) : ∑ i, w z i ≤ √(n:ℝ) := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n)) (w z) (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,← wx,(px z).2,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,one_mul] at h
  nlinarith [Real.sq_sqrt (np n).le,Real.sqrt_nonneg (n:ℝ)]

#print axioms drift
#print axioms pr
#print axioms ws
end
end Bandit

