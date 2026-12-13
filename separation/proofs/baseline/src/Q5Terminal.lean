import Q5Channel

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k K T : ℕ} {X Y I : Type} {q e q' e' c : ℝ}

open Review.Engine
variable {b L P d : ℝ}

open Paper01.Upper.IntervalSolver
variable [NeZero n]

theorem side_excess (A : Board n) (z : Label n → ℝ) (pos : ∀ i,0 ≤ z i) (b : Bool) :
    E (fun i => cmp A (b,i)) (fun i => z (b,i)) ≤ E (cmp A) z := by
  unfold E
  conv_rhs => rw [Fintype.sum_prod_type]
  have nn (u : Bool) : 0 ≤ ∑ i, cmp A (u,i)*z (u,i) :=
    sum_nonneg fun _ _ => mul_nonneg ((cmp_light A).1 _) (pos _)
  exact single_le_sum (f:=fun u => ∑ i, cmp A (u,i)*z (u,i)) (fun u _ => nn u) (mem_univ b)

theorem finish_tally (hT : 0<T) (hK : 0<K) (A : Board n) (F : ℕ → Path n K)
    (Z : ℕ → ℝ) (pay : ∀ j<T,center A (F j) = Z j)
    (z : Label n → ℝ) (pos : ∀ i,0 ≤ z i)
    (bound : ∀ i,tally A F i 0 T ≤ z i + d)
    (mass : E (cmp A) z ≤ 2) :
    |(∑ j ∈ range T,Z j)/T-gameValue (realGame A)| ≤ (d+2)/T := by
  have h (b : Bool) (hp : Prob (fun i => cmp A (b,i))) :
      (∑ j ∈ range T,E (fun i => cmp A (b,i)) (fun i => dev A (F j) (b,i))) ≤ d+2 := by
    rw [←E_range (fun i => cmp A (b,i)) (fun i j => dev A (F j) (b,i))]
    apply le_trans (b:=E (fun i => cmp A (b,i)) (fun i => z (b,i)+d))
    · apply E_mono hp
      intro i
      simpa only [tally,Nat.Ico_zero_eq_range] using bound (b,i)
    rw [E_add,E_const hp,add_comm]
    exact add_le_add le_rfl ((side_excess A z pos b).trans mass)
  have hi := h false (dual A).q.property
  have lo := h true (dual A).p.property
  have y : (∑ j ∈ range T,(gameValue (realGame A) - Z j)) ≤ d+2 := by
    apply le_trans _ lo
    apply sum_le_sum
    intro j hj
    rw [←pay j (mem_range.mp hj)]
    exact (cmp_mean hK A (F j)).1
  have x : (∑ j ∈ range T,(Z j - gameValue (realGame A))) ≤ d+2 := by
    apply le_trans _ hi
    apply sum_le_sum
    intro j hj
    rw [←pay j (mem_range.mp hj)]
    exact (cmp_mean hK A (F j)).2
  simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at y x
  have tp : 0 < (T:ℝ) := Nat.cast_pos.mpr hT
  rw [div_sub' tp.ne',abs_div,abs_of_pos tp]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,x⟩) tp.le

#print axioms finish_tally
end
end Review

