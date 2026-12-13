import Z3Track
import U3Det

namespace Thin
open Batch2 Real BinaryReduction.FrontTwoBatch Finset
open scoped Classical
noncomputable section
variable {n M : ℕ} [NeZero n] {s : ℝ} (P : Param n M s)

omit [NeZero n] in
theorem Param.mp (P : Param n M s) : 0 < (M:ℝ) := by have := P.m; linarith
omit [NeZero n] in
theorem Param.np (P : Param n M s) : 0 < (n:ℝ) := lt_of_lt_of_le (show 0 < (M:ℝ)^6 by have := P.mp; positivity) P.size
omit [NeZero n] in
theorem Param.cp : 0 < charge P := by
  have := P.mp;have := P.np;have := P.hp;unfold charge;positivity
omit [NeZero n] in
theorem Param.lp (h : Param n M s) : 0 < limit n M := by
  have := h.mp;have := h.np;unfold limit;positivity
omit [NeZero n] in
theorem Param.first : (M:ℝ)^4 ≤ n*P.p := by
  have m := P.mp
  apply le_of_mul_le_mul_right _ m
  calc
    _ = (M:ℝ)^5 := by ring
    _ ≤ (M:ℝ)^6 := pow_le_pow_right₀ (by linarith [P.m]) (by decide)
    _ ≤ n := P.size
    _ ≤ n*P.p*M := by rw [mul_assoc]; exact le_mul_of_one_le_right P.np.le P.pm
omit [NeZero n] in
theorem Param.one : 1 ≤ n*P.p :=
  le_trans (one_le_pow₀ (by linarith [P.m])) P.first
omit [NeZero n] in
theorem mult_one (t : ℕ) : 1 ≤ mult P t := by
  have := P.hp
  exact Real.one_le_exp_iff.mpr (by positivity)
omit [NeZero n] in
theorem mult_pos (t : ℕ) : 0 < mult P t := exp_pos _
omit [NeZero n] in
theorem mult_next (t : ℕ) : mult P (t+1) = exp (4*P.l^2/P.p) * mult P t := by
  unfold mult
  rw [←exp_add,Nat.cast_add,Nat.cast_one]
  congr 1;ring
omit [NeZero n] in
theorem mult_err {t : ℕ} (h : t≤M) :
    (M:ℝ)^8 * mult P t ≤ exp (P.l*P.H) := by
  have := P.hp
  apply le_trans _ P.error
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by positivity))) (by positivity)
omit [NeZero n] in
theorem label_card (n : ℕ) : Fintype.card (Label n) = 2*n := by
  simp [Label,Fintype.card_prod]
omit [NeZero n] in
theorem epos (x : Match P) : 0 ≤ err P x := sum_nonneg (fun _ _ => (exp_pos _).le)

variable {P} {J t : ℕ} {x : Match P} {a : Grid n J}
theorem Reach.positives (r : Reach P (board a) t x) (h : 0<J) :
    0 ≤ wt P x ∧ 0 ≤ neg P x := by
  refine ⟨sum_nonneg (fun i _ => le_trans zero_le_one (w_ge (r.valid h i))),
    sum_nonneg (fun i _ => sub_nonneg.mpr ?_)⟩
  exact Real.one_le_exp_iff.mpr (mul_nonneg P.ld.le (d_nonneg (r.valid h i)))

theorem Reach.pieces (r : Reach P (board a) t x) (h : 0<J) (ht : t≤M)
    (b : raw P t x < 1) :
    wt P x ≤ limit n M ∧ err P x ≤ limit n M * mult P t ∧
    neg P x ≤ (M:ℝ)^6 * mult P t ∧ (x.cost:ℝ) ≤ charge P := by
  obtain ⟨w,d⟩ := r.positives h
  have e := epos P x
  have m := P.mp
  have q := P.cp
  have u := P.lp
  have v := mult_pos P t
  have a1 := div_nonneg w u.le
  have a2 := div_nonneg e (mul_pos u v).le
  have a3 := div_nonneg d (show 0 ≤ (M:ℝ)^6*mult P t by positivity)
  have a4 := div_nonneg (Nat.cast_nonneg (α:=ℝ) x.cost) q.le
  have a5 := div_nonneg (sub_nonneg.mpr (Nat.cast_le (α:=ℝ) |>.mpr ht))
    (show 0 ≤ 64*(M:ℝ) by positivity)
  unfold raw at b
  exact ⟨(div_le_one u).mp (by linarith),(div_le_one (mul_pos u v)).mp (by linarith),
    (div_le_one (show 0<(M:ℝ)^6*mult P t by positivity)).mp (by linarith),
    (div_le_one q).mp (by linarith)⟩

theorem Reach.slight (r : Reach P (board a) t x) (h : 0<J) (ht : t≤M)
    (b : raw P t x < 1) (i : Label n) :
    (x.X i).w ≤ exp (P.η*(P.H-2*P.η*t)) := by
  apply le_trans (show (x.X i).w ≤ wt P x from single_le_sum
    (fun j _ => le_trans zero_le_one (w_ge (r.valid h j))) (mem_univ i))
  apply le_trans (r.pieces h ht b).1
  apply le_trans P.weight
  have := P.he
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) (by positivity)) _) P.he.le)

theorem Reach.exclusion (r : Reach P (board a) t x) (h : 0<J) (ht : t≤M)
    (b : raw P t x < 1) (alive : ¬ x.dead) (i : Label n) (hi : initial P x.seed i=true) :
    (x.X i).hot=false := by
  induction r with
  | start => rfl
  | @move t x r d ih =>
    have f := not_or.mp alive
    have y : raw P t x < 1 := by rw [←r.time];exact lt_of_not_ge f.2
    have e := ih (by omega) y f.1 hi
    apply Bool.eq_false_iff.mpr
    intro hh
    have a' := hot_next (p:=P.p) (η:=P.η) (H:=P.H) (x:=x.X i)
      (g:=gain (board a) d.1 i) (z:=d.2) e hh
    have q := (r.move d).valid h i
    rw [hi] at q
    exact (not_lt_of_ge (initial_bound q P.he P.eu ((r.move d).slight h ht b i))) a'

#print axioms Reach.exclusion
#print axioms Reach.pieces
end
end Thin

