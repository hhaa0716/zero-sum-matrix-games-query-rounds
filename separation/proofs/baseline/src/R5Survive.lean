import R5Twin
import Edge2Reward

namespace RoundBudget
open Matched Real Finset Paper01 Paper01.FirstReadNormalForm Paper01.Adaptive
open scoped Classical
noncomputable section
variable {n R : ℕ} {s p q : ℝ}

variable {r z k t j : ℕ} {d : ℝ}
variable (C : Fin n → Fin r → Fin z) (I : Fin r → Fin n) (W : Fin r → Fin z)


open Paper01.Upper.IntervalSolver

theorem weak_zero [NeZero n] (leaf : largeLeaf C 1) :
    value (paint (past C I W r)) ≤ 0 := by
  obtain ⟨b,h⟩ := card_pos.mp (leaf W)
  have v := (mem_filter.mp h).2
  let y : Mix (Fin n) := ⟨fun c => if b=c then 1 else 0,
    by intro c;dsimp;split <;> norm_num,by simp⟩
  apply (bounds_value (y:=y) (bounds01 _ y).1 ?_).2
  intro i
  have no : ¬past C I W r (i,b) := by
    rintro ⟨j,hj,_,_,e⟩;exact e (v j hj)
  unfold mean
  rw [sum_eq_single b]
  · simp [table,paint,Matched.val,no]
  · intro j _ hj;simp [y,hj.symm]
  simp

theorem strong_one (L : Fin r) :
    1/(r:ℝ) ≤ value (paint (fake C I W L)) := by
  apply leafStrong C I W L (p:=0)
  unfold law Law.joint
  apply prod_pos
  intro c _
  by_cases h : fake C I W L c <;> norm_num [paint,h,coin]

def weightLive (y : Mix (Fin n)) :=
  ∑ b, if live C W r b then y.val b else 0

theorem tail_mass [NeZero n] (leaf : largeLeaf C 1) (L : Fin r) (hL : L.val+1=r)
    (y : Mix (Fin n)) (h : Edge2.Secure s (matrix (paint (past C I W r))) y) :
    1 - r*s ≤ weightLive C W y := by
  let A := paint (past C I W r)
  have u (l : Fin r) : mean y (table A (I l)) ≤ s := by
    have x := h (I l)
    change mean y (Edge2.RealBoard (matrix A) (I l)) ≤ gameValue (Edge2.RealBoard (matrix A)) + s at x
    have eq : Edge2.RealBoard (matrix A) = table A := sameTable A
    rw [eq] at x
    exact x.trans (by linarith [show gameValue (table A) ≤ 0 from weak_zero C I W leaf])
  have k : ∑ b, y.val b ≤ ∑ b, ((if live C W r b then y.val b else 0) +
      ∑ l, y.val b * table A (I l) b) := by
    apply sum_le_sum
    intro b _
    have pos (l : Fin r) : 0 ≤ y.val b * table A (I l) b :=
      mul_nonneg (y.property.1 b) (by unfold table Matched.val;split <;> norm_num)
    by_cases g : live C W r b
    · rw [if_pos g];exact le_add_of_nonneg_right (sum_nonneg fun l _ => pos l)
    rw [if_neg g,zero_add]
    have ex : ∃ l, past C I W r (I l,b) := by
      obtain ⟨l,w|⟨eq,hb⟩⟩ := covered C I W L b
      · obtain ⟨j,_,e,x,d⟩ := w
        exact ⟨l,j,j.isLt,e,x,d⟩
      refine ⟨l,L,L.isLt,eq,hb,?_⟩
      intro e;apply g;intro j hj
      by_cases z : j=L
      · subst j;exact e
      exact hb j (by have : j.val≠L.val := fun x => z (Fin.ext x);omega)
    obtain ⟨l,p⟩ := ex
    have one : table A (I l) b = 1 := by simp [table,A,paint,Matched.val,p]
    exact le_trans (show y.val b ≤ y.val b * table A (I l) b by simp [one])
      (single_le_sum (f:=fun j => y.val b * table A (I j) b) (fun j _ => pos j) (mem_univ l))
  rw [y.property.2,sum_add_distrib,sum_comm (f:=fun b l => y.val b * table A (I l) b)] at k
  have a := sum_le_sum (s:=univ) (fun l _ => u l)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  unfold mean at a
  unfold weightLive
  linarith only [a,k]

theorem tail_digit (L : Fin r) (y : Mix (Fin n)) :
    ∑ a, weightLive C (Function.update W L a) y ≤ 1 := by
  unfold weightLive
  rw [sum_comm,←y.property.2]
  apply sum_le_sum
  intro b _
  rw [sum_eq_single (C b L)]
  · split <;> first | exact le_rfl | exact y.property.1 b
  · intro a _ ne
    apply if_neg
    intro h;apply ne
    simpa using (h L L.isLt).symm
  simp

#print axioms weak_zero
#print axioms strong_one
#print axioms tail_mass
#print axioms tail_digit

end
end RoundBudget

