import Z3Progress
import W4Base

namespace Thin
open Batch2 Real BinaryReduction.FrontTwoBatch Finset
open scoped Classical
noncomputable section
variable {n M : ℕ} [NeZero n] {s : ℝ} (P : Param n M s)
variable {J t : ℕ}

def capLoss (A : Board n) (t : ℕ) (x : Match P) := min 1 (credit P A t x)
def changeAt (A : Board n) (t : ℕ) (x : Match P) (c : Cell n) (z : Bool) :=
  capLoss P A (t+1) (next P A x (c,z)) - capLoss P A t x
def mix (A : Board n) (t : ℕ) (x : Match P) (c : Cell n) :=
  P.p * changeAt P A t x c true + (1-P.p)*changeAt P A t x c false

variable {P} {a : Grid n J} {x : Match P}

theorem Reach.cap_nn (r : Reach P (board a) t x) (h : 0<J) (ht : t≤M) :
    0 ≤ capLoss P (board a) t x := by
  have ⟨b,d⟩ := r.positives h
  have q := P.cp
  have m := P.mp
  have e := epos P x
  have l := P.lp
  have g := mult_pos P t
  have u := sub_nonneg.mpr (Nat.cast_le (α:=ℝ) |>.mpr ht)
  refine le_min zero_le_one ?_
  unfold credit
  split
  · unfold raw
    positivity
  exact zero_le_one

theorem Reach.mix_small (r : Reach P (board a) t x) (h : 0<J) (ht : t≤M) (c : Cell n) :
    mix P (board a) t x c ≤ 1 := by
  apply two
  all_goals
    unfold changeAt
    exact le_trans (sub_le_self _ (r.cap_nn h ht)) (min_le_left _ _)

theorem Reach.mix_le (r : Reach P (board a) t x) (h : 0<J) (ht : t≤M) (c : Cell n) :
    mix P (board a) t x c ≤ coeff P (board a) t x *
      ∑ i, gain (board a) c i * mass (see P x) i := by
  by_cases e : credit P (board a) t x < 1
  · refine le_trans ?_ (r.credit_up h ht c)
    unfold mix changeAt capLoss
    rw [min_eq_right e.le]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (sub_le_sub (min_le_right _ _) le_rfl) P.hp.le)
      (mul_le_mul_of_nonneg_left (sub_le_sub (min_le_right _ _) le_rfl) (sub_nonneg.mpr P.pu))
  rw [coeff,if_neg e,zero_mul]
  apply two
  all_goals
    unfold changeAt capLoss
    rw [min_eq_left (le_of_not_gt e)]
    exact sub_nonpos.mpr (min_le_left _ _)

theorem Reach.average (r : Reach P (board a) t x) (h : 0<J) (ht : t≤M)
    (q : Cell n → ℝ) (qn : ∀ c, 0 ≤ q c)
    (z : ∑ c, q c * (∑ i, gain (board a) c i * mass (see P x) i) = 0) :
    ∑ c, q c * mix P (board a) t x c ≤ 0 := by
  calc
    _ ≤ ∑ c, q c * (coeff P (board a) t x * (∑ i, gain (board a) c i * mass (see P x) i)) :=
      sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (r.mix_le h ht c) (qn c)
    _ = coeff P (board a) t x * ∑ c, q c * (∑ i, gain (board a) c i * mass (see P x) i) := by
      rw [mul_sum];apply sum_congr rfl;intros;ring
    _ = 0 := by rw [z,mul_zero]

theorem back (P : Param n M s) (A : Board n) (x : Match P) (t : ℕ) (ht : x.t=t)
    (d : Act n) (ok : credit P A (t+1) (next P A x d) < 1) :
    credit P A t x < 1 := by
  unfold credit at ok
  split at ok
  · rename_i u
    have e : ¬(x.dead ∨ 1 ≤ raw P x.t x) := u.2
    rw [ht] at e
    rw [credit,if_pos ⟨u.1,(not_or.mp e).1⟩]
    exact lt_of_not_ge (not_or.mp e).2
  exact ((lt_irrefl _) ok).elim

#print axioms Reach.average
#print axioms back
end
end Thin

