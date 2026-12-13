import Z3Bill
import S3Cancel

namespace Thin
open Batch2 Real BinaryReduction.FrontTwoBatch Finset
open scoped Classical
noncomputable section
variable {n M : ℕ} [NeZero n] {s : ℝ} (P : Param n M s)

def coeff (A : Board n) (t : ℕ) (x : Match P) :=
  if credit P A t x < 1 then P.η / limit n M else 0

variable {P} {J t : ℕ} {x : Match P} {a : Grid n J}
theorem Reach.credit_up (r : Reach P (board a) t x) (h : 0<J) (ht : t≤M)
    (c : Cell n) :
    P.p*(credit P (board a) (t+1) (next P (board a) x (c,true)) - credit P (board a) t x) +
    (1-P.p)*(credit P (board a) (t+1) (next P (board a) x (c,false)) - credit P (board a) t x) ≤
    coeff P (board a) t x * (∑ i, gain (board a) c i * mass (see P x) i) := by
  unfold coeff
  by_cases f : credit P (board a) t x < 1
  · rw [if_pos f]
    unfold credit at f
    split at f
    · rename_i g
      have d : ¬(x.dead ∨ 1 ≤ raw P x.t x) := not_or.mpr ⟨g.2,by rw [r.time];exact not_le.mpr f⟩
      have l (z : Bool) : credit P (board a) (t+1) (next P (board a) x (c,z)) =
          raw P (t+1) (next P (board a) x (c,z)) := if_pos ⟨g.1,d⟩
      rw [l,l,credit,if_pos g]
      linarith only [r.spend h ht f g.2 g.1 c]
    · exact False.elim ((lt_irrefl _) f)
  rw [if_neg f,zero_mul]
  have y (z : Bool) : credit P (board a) (t+1) (next P (board a) x (c,z)) = 1 := by
    apply if_neg
    rintro ⟨cv,alive⟩
    have k : ¬ (x.dead ∨ 1 ≤ raw P x.t x) := alive
    rw [r.time] at k
    exact f (by rw [credit,if_pos ⟨cv,(not_or.mp k).1⟩];exact lt_of_not_ge (not_or.mp k).2)
  rw [y,y]
  linarith

theorem progress_ok (P : Param n M s) (h : 0<J) (ht : t<M)
    (w : Grid n J → ℝ) (x : Grid n J → Match P) (v : ShowGame n)
    (hw : ∀ a, 0 ≤ w a) (r : ∀ a, Reach P (board a) t (x a))
    (hv : ∀ a, w a ≠ 0 → see P (x a) = v) :
    ∃ d, ∑ a, w a * (credit P (board a) (t+1) (next P (board a) (x a) d) -
      credit P (board a) t (x a)) ≤ 0 := by
  by_cases z : ∀ a, w a = 0
  · exact ⟨((0,0),false),by simp [z]⟩
  obtain ⟨a,ha⟩ := not_forall.mp z
  have m := (r a).mass_pos h
  rw [hv a ha] at m
  let W := fun b => w b * coeff P (board b) t (x b)
  obtain ⟨c,hc⟩ := cancel (mass v) m.1 m.2 board W
  let F := fun (j : Bool) (b : Grid n J) => w b *
    (credit P (board b) (t+1) (next P (board b) (x b) (c,j)) -
      credit P (board b) t (x b))
  have k : P.p*(∑ b, F true b)+(1-P.p)*(∑ b, F false b) ≤ 0 := by
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply le_trans _ hc
    apply sum_le_sum
    intro b _
    by_cases wb : w b=0
    · simp [F,W,wb]
    have y := (r b).credit_up h ht.le c
    rw [hv b wb] at y
    unfold W F
    linarith only [mul_le_mul_of_nonneg_left y (hw b)]
  by_cases u : (∑ b, F true b) ≤ 0
  · exact ⟨(c,true),u⟩
  refine ⟨(c,false),show (∑ b, F false b) ≤ 0 from ?_⟩
  by_contra! e
  exact (not_lt_of_ge k) (add_pos_of_pos_of_nonneg (mul_pos P.hp (lt_of_not_ge u))
    (mul_nonneg (sub_nonneg.mpr P.pu) e.le))

#print axioms Reach.credit_up
#print axioms progress_ok
end
end Thin

