import J5Slice
import J5Contract

namespace J5Hull
open Finset Matched
open scoped Classical
noncomputable section
variable {m t M : ℕ}

variable {I : Type} [Fintype I] [Nonempty I]

theorem orth (i j : Fin M) (x y : ℝ) :
    (signs M).E (fun b => (rad (b i)*x)*(rad (b j)*y)) = if j = i then x*y else 0 := by
  by_cases e : j=i
  · subst j
    have a (b : Tape M) : rad (b i) * x * (rad (b i) * y) = x*y := by
      unfold rad;split <;> ring
    simp [a]
  unfold signs
  rw [Law.fresh _ i,if_neg e,← Law.const (Law.joint (fun _ : Fin M => coin (1/2))) 0]
  congr 1;funext b
  rw [coin_e (by norm_num) (by norm_num)]
  simp [e,rad];split_ifs <;> ring

theorem energy (x : Vec M) :
    (signs M).E (fun b => (∑ i, rad (b i)*x i)^2) = ∑ i, x i^2 := by
  have e (b : Tape M) : (∑ i, rad (b i)*x i)^2 =
      ∑ i, ∑ j, (rad (b i)*x i)*(rad (b j)*x j) := by
    rw [sq,sum_mul];simp only [mul_sum]
  simp only [e]
  rw [Law.sumE (signs M) (fun i b => ∑ j, (rad (b i)*x i)*(rad (b j)*x j))]
  apply sum_congr rfl
  intro i _
  rw [Law.sumE (signs M) (fun j b => (rad (b i)*x i)*(rad (b j)*x j))]
  simp [orth,sq]

theorem linear (w : I → Vec m) (norm : ∀ i, ∑ j, w i j ^ 2 ≤ 1)
    (A : Fin M → Slice m t) (hm : 0 < m) (big : 10^12*m ≤ M) :
    (signs M).E (fun b => peak fun i => ∑ k, rad (b k)* X (w i) (A k)) ≤
        (M:ℝ)/1000000 := by
  let a := (M:ℝ)/1000000
  have bm : 10^12*(m:ℝ) ≤ M := by exact_mod_cast big
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have pa : 0 < a := by unfold a;linarith
  let Y (b : Tape M) (j : Fin m) := ∑ k, rad (b k)*z (A k) j
  have bound (b : Tape M) (i : I) :
      2*a*(∑ k, rad (b k)*X (w i) (A k)) ≤ a^2 + ∑ j, Y b j ^ 2 := by
    have e : (∑ k, rad (b k)*X (w i) (A k)) = ∑ j, w i j * Y b j := by
      simp only [X,Y,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [e,mul_sum]
    have le (j : Fin m) :
        2*a*(w i j*Y b j) ≤ a^2*(w i j)^2 + Y b j ^2 := by
      nlinarith [sq_nonneg (a*w i j-Y b j)]
    refine (sum_le_sum (fun j _ => le j)).trans ?_
    rw [sum_add_distrib,← mul_sum]
    exact add_le_add_left (mul_le_of_le_one_right (sq_nonneg _) (norm i)) _
  have peakBound (b : Tape M) :
      2*a*peak (fun i => ∑ k, rad (b k)*X (w i) (A k)) ≤ a^2 + ∑ j, Y b j ^ 2 := by
    obtain ⟨i,e⟩ := get (fun i => ∑ k, rad (b k)*X (w i) (A k))
    rw [←e]; exact bound b i
  have avg := (signs M).mono peakBound
  rw [Law.smul,Law.add,Law.const,Law.sumE _ (fun j b => Y b j^2)] at avg
  have e (j : Fin m) : (signs M).E (fun b => Y b j^2) = ∑ k, z (A k) j :=
    (energy (fun k => z (A k) j)).trans (sum_congr rfl fun _ _ => zs _ _)
  simp only [e] at avg
  rw [sum_comm] at avg
  simp only [zsum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at avg
  have tm : t ≤ m := by
    have b : 0 < M := by omega
    simpa [(A ⟨0,b⟩).property] using card_le_univ (A ⟨0,b⟩).val
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*a)
  have t' : (t:ℝ) ≤ m := by exact_mod_cast tm
  unfold a at *
  linarith only [avg,mul_le_mul_of_nonneg_left t' (Nat.cast_nonneg M),
    mul_le_mul_of_nonneg_left bm (Nat.cast_nonneg M)]

#print axioms linear
end
end J5Hull