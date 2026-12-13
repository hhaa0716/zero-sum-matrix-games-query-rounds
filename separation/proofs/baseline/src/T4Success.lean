import T4Pair

namespace Bandit
open Batch2 Real Finset
noncomputable section
variable {n : ℕ} [NeZero n]

variable {N T : ℕ} [NeZero N]
def miss (g : Game n) (T : ℕ) (s : ℝ) (a : ℝ) : ℝ := if |a/T-g.v| ≤ s/2 then 0 else 1
def risk (N : ℕ) [NeZero N] (g : Game n) (T : ℕ) (s η : ℝ) (t : ℕ) (z : Run n) :=
  E (unif (Tape N t)) (fun w => miss g T s (play g.A η t w z))

theorem riskBounds (N : ℕ) [NeZero N] (g : Game n) (T : ℕ) (s η : ℝ) (t : ℕ) (z : Run n) :
    risk N g T s η t z ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨E_nn (pu _) (fun i => by unfold miss;split <;> norm_num),?_⟩
  apply le_trans _ (E_const (pu (Tape N t)) 1).le
  exact E_mono (pu _) (fun _ => by unfold miss;split <;> norm_num)

theorem forward (N : ℕ) [NeZero N] (g : Game n) (T : ℕ) (s η : ℝ) (t : ℕ) (z : Run n) :
    risk N g T s η (t+1) z ≤
      E (dice z) (fun a => risk N g T s η t (advance g.A η z a)) + (Fintype.card (Pair n):ℝ)/N := by
  unfold risk
  rw [splitTape]
  simp only [play]
  exact (sampler N (pd z)).choose_spec (fun a => risk N g T s η t (advance g.A η z a))
    (fun _ => (riskBounds _ _ _ _ _ _ _).1) (fun _ => (riskBounds _ _ _ _ _ _ _).2)

theorem finish {g : Game n} {T : ℕ} {η s : ℝ} {z : Run n} {c : Books}
    (ht : 0 < (T:ℝ)) (he : 0 < η) (h : Inv g η T z c) :
    miss g T s z.total * (η*(T*s/2)*√(n:ℝ)) ≤ value n c := by
  apply le_trans _ (terminal h)
  unfold miss
  split
  · rw [zero_mul];positivity
  · rename_i e
    rw [one_mul]
    apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
    apply mul_le_mul_of_nonneg_left _ he.le
    have b : |z.total/T - g.v| = |z.total-T*g.v| / T := by
      rw [show z.total/T-g.v = (z.total-T*g.v)/T by field_simp,
        abs_div,abs_of_pos ht]
    rw [b] at e
    linarith [(lt_div_iff₀ ht).mp (not_le.mp e)]

set_option maxHeartbeats 700000 in
theorem bound (N : ℕ) [NeZero N] {g : Game n} {T : ℕ} {η s : ℝ}
    (ht : 0 < (T:ℝ)) (he : 0 < η) (hs : 0 < s)
    (t : ℕ) {k : ℕ} {z : Run n} {c : Books} (hk : k+t=T) (h : Inv g η k z c) :
    risk N g T s η t z ≤
      (value n c + t*(24*η^2*n))/(η*(T*s/2)*√(n:ℝ)) + t*((Fintype.card (Pair n):ℝ)/N) := by
  have hn := np n
  have pos : 0 < η*(T*s/2)*√(n:ℝ) := by positivity
  induction t generalizing k z c with
  | zero =>
    have eq : k=T := by omega
    subst k
    simp only [risk,play,E_const (pu _),Nat.cast_zero,zero_mul,add_zero]
    exact (le_div_iff₀ pos).mpr (finish ht he h)
  | succ t ih =>
    apply (forward N g T s η t z).trans
    have e (a : Pair n) := ih (show k+1+t=T by omega) (nextInv h he.le a)
    apply le_trans (add_le_add (E_mono (pd z) e) le_rfl)
    let d := η*(T*s/2)*√(n:ℝ)
    have q (f : Pair n → ℝ) : E (dice z) (fun a => f a / d) = E (dice z) f / d := by
      simp only [E,div_eq_mul_inv,← mul_assoc,← sum_mul]
    rw [E_add,E_const (pd z),q,E_add,E_const (pd z)]
    push_cast
    have b := div_le_div_of_nonneg_right
      (add_le_add (totalStep g η z c) (le_refl ((t:ℝ)*(24*η^2*n)))) pos.le
    unfold d
    apply le_trans (add_le_add (add_le_add b le_rfl) le_rfl)
    exact le_of_eq (by ring)

#print axioms forward
#print axioms finish
#print axioms bound
end
end Bandit

