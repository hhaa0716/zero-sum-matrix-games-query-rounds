import Q5Action
import Q5Hybrid
import Batch2Samples

namespace Review.Stair
open Paper01.Upper.IntervalSolver Batch2 Thin Finset Real BinaryReduction.FrontTwoBatch
open Edge2.Coarse.Stair (logN diverges)
open scoped Classical
noncomputable section
variable {n J m k r t : ℕ} {q z δ e C d : ℝ}

abbrev Vec (n : ℕ) := Mix (Fin n)
abbrev SetN (n : ℕ) := Finset (Fin n)
abbrev Pay (n : ℕ) := Fin n → Fin n → ℝ

def avg (hm : 0 < m) (u : Fin m → Fin n) : Vec n :=
  Batch2.push u ⟨fun _ => (m:ℝ)⁻¹,fun _ => by positivity, by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]⟩

theorem eval_avg (hm : 0 < m) (u : Fin m → Fin n) (f : Fin n → ℝ) :
    mean (avg hm u) f = empirical (bag u) f := by
  unfold avg
  rw [push_mean,emp_eq]
  simp only [E,← mul_sum,div_eq_inv_mul]

def leftOver (S : SetN n) (p : Vec n) (A : Pay n) (z : ℝ) :=
  S.filter fun i => z < mean p (A i)

theorem small (hm : 0 < m) (hδ : 0 < δ) (S : SetN n) (p : Vec n) (A : Pay n)
    (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1) (z : ℝ) :
    E (tuple m p.val) (fun u => ((leftOver S (avg hm u) A (z+δ)).card:ℝ)) ≤
      ((leftOver univ p A z).card:ℝ) + n*exp (-(m*δ^2)) := by
  let P := tuple m p.val
  have hp : Prob P := iid_prob p.property m
  let B := leftOver univ p A z
  let f (i : Fin n) (u : Fin m → Fin n) : ℝ :=
    if z+δ < mean (avg hm u) (A i) then 1 else 0
  have one (i : Fin n) : E P (f i) ≤ (if i ∈ B then 1 else 0) + exp (-(m*δ^2)) := by
    split
    · apply le_trans (b:=E P (fun _ => 1))
      · apply E_mono hp
        intro u; unfold f; split <;> norm_num
      · rw [E_const hp];linarith [exp_pos (-(m*δ^2))]
    · rename_i ne
      have fit : mean p (A i) ≤ z := le_of_not_gt fun h =>
        ne (mem_filter.mpr ⟨mem_univ _,h⟩)
      rw [zero_add]
      apply le_trans (b:=exp ((2*m*δ)^2/(8*m)-2*m*δ^2))
      · apply chernoff p.property (hA i) hm
        intro u
        unfold f
        split
        · rename_i h
          rw [eval_avg] at h
          have w : δ ≤ empirical (bag u) (A i) - E p.val (A i) :=
            show δ ≤ empirical (bag u) (A i) - mean p (A i) by linarith
          exact Or.inr ⟨rfl,by nlinarith only [mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ (m:ℝ)*δ)]⟩
        · exact Or.inl rfl
      · rw [Real.exp_le_exp, show (2*m*δ)^2/(8*m) = (m:ℝ)*δ^2/2 by field_simp;ring]
        nlinarith [show 0 ≤ (m:ℝ)*δ^2 by positivity]
  apply le_trans (b:=E P (fun u => ∑ i, f i u))
  · apply E_mono hp
    intro u
    have inc : leftOver S (avg hm u) A (z+δ) ⊆ leftOver univ (avg hm u) A (z+δ) :=
      filter_subset_filter _ (subset_univ _)
    apply le_trans (Nat.cast_le.mpr (card_le_card inc))
    simp only [f,← sum_filter,leftOver,sum_const,nsmul_eq_mul,mul_one,le_refl]
  · have y := sum_le_sum (s:=univ) fun i _ => one i
    rw [sum_add_distrib, ← sum_filter,filter_mem_eq_inter,univ_inter] at y
    simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin] at y
    unfold E at y ⊢
    simp only [mul_sum]
    rw [sum_comm]
    exact y

#print axioms small
end
end Review.Stair
