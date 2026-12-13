import Z3Facts
import U3Moment

namespace Thin
open Batch2 Real BinaryReduction.FrontTwoBatch Finset
open scoped Classical
noncomputable section
variable {n M : ℕ} [NeZero n] {s : ℝ} (P : Param n M s)

def mass (v : ShowGame n) (i : Label n) :=
  if (v.labels i).on then (v.labels i).w else 0

variable {P} {J t : ℕ} {x : Match P} {a : Grid n J}
theorem Reach.mass_pos (r : Reach P (board a) t x) (h : 0<J) :
    (∀ i,0 ≤ mass (see P x) i) ∧ ∀ b,0 < mass (see P x) (b,0) := by
  constructor
  · intro i
    have w := w_ge (r.valid h i)
    unfold mass
    split
    · exact zero_le_one.trans w
    · exact le_rfl
  intro b
  have v := r.valid h (b,0)
  have k : initial P x.seed (b,0)=true := by simp [initial]
  rw [k] at v
  simp only [mass,see,State.seen,on_initial v,if_true]
  exact zero_lt_one.trans_le (w_ge v)

theorem Reach.wt_up (r : Reach P (board a) t x) (h : 0<J) (c : Cell n) (z : Bool) :
    wt P (next P (board a) x (c,z)) ≤ wt P x +
      P.η*(∑ i, gain (board a) c i * mass (see P x) i) + 2*n := by
  have u : (2:ℝ)*n=∑ _i : Label n, (1:ℝ) := by simp
  rw [u,wt,wt,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [←mul_assoc]
  exact w_step _ _ _ _ _ z (r.valid h i) P.he P.eu (gain_bound_grid a h c i)

omit [NeZero n] in
theorem err_up (P : Param n M s) (x : Match P) (a : Grid n J) (h : 0<J) (c : Cell n) :
    P.p*err P (next P (board a) x (c,true)) +
      (1-P.p)*err P (next P (board a) x (c,false)) ≤
        exp (4*P.l^2/P.p)*err P x + 2*n := by
  have u : (2:ℝ)*n=∑ _i : Label n, (1:ℝ) := by simp
  simp only [err,u,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  exact e_step (η:=P.η) (H:=P.H) (x.X i) P.hp P.pu P.ld P.lu (gain_bound_grid a h c i)

theorem Reach.neg_up (r : Reach P (board a) t x) (h : 0<J) (c : Cell n)
    (e : ((heated P x).card:ℝ) ≤ (M:ℝ)^4) :
    P.p*neg P (next P (board a) x (c,true)) +
      (1-P.p)*neg P (next P (board a) x (c,false)) ≤
        exp (4*P.l^2/P.p)*neg P x + (M:ℝ)^4 := by
  have u : ((heated P x).card:ℝ) = ∑ i, if (x.X i).hot then (1:ℝ) else 0 := by
    rw [←sum_filter]
    simp [heated]
  refine le_trans ?_ (add_le_add le_rfl e)
  simp only [neg,u,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  exact d_step (x.X i) P.hp P.pu P.ld P.lu (gain_bound_grid a h c i) (r.valid h i)

#print axioms Reach.wt_up
#print axioms err_up
#print axioms Reach.neg_up
end
end Thin

