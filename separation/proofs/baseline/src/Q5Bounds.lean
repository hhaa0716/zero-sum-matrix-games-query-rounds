import Q5General
import M5Compile

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k : ℕ} {X Y I : Type} {q e q' e' : ℝ}

open Filter BinaryReduction.WholeWindow Bandit
open Edge2.Coarse.Stair (logN diverges)
open RoundBudget (depth star_log star_factor star_mono)
variable {δ ρ s : ℝ}

theorem log_steps (k : ℕ) : ∀ᶠ x : ℝ in atTop,
    RoundBudget.star x = RoundBudget.star (logN k x) + k := by
  induction k with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ k ih =>
    filter_upwards [tendsto_log_atTop.eventually ih,eventually_gt_atTop (1:ℝ)] with x e hx
    rw [star_log hx,e,logN,Nat.add_assoc]

theorem grid_size (hs : 0<s) : ∃ J : ℕ, 0<J ∧ 1/(J:ℝ) ≤ s := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (1/s)
  have jp : 0 < (J:ℝ) := lt_trans (by positivity) hJ
  exact ⟨J,Nat.cast_pos.mp jp,(div_le_iff₀ jp).mpr
    (by linarith [(div_lt_iff₀ hs).mp hJ])⟩

theorem lemma12 (hd : 0<δ) (hd1 : δ<1/4) (hr : 0<ρ) (_hr1 : ρ<1)
    {j : ℕ} (_hj : 2≤j) :
    ∃ (r : ℕ) (C : ℝ), 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ J, 0<J →
      ∀ rows cols : Finset (Fin n),
      (j=2 ∨ ((rows.card:ℝ) ≤ n/(log (log n))^2 ∧ (cols.card:ℝ) ≤ n/(log (log n))^2)) →
      Can r (C*n*logN j n) ρ (fun (a : Grid n J) x => Hybrid δ rows cols (realGame (board a)) x) := by
  obtain ⟨T,R,C,hC,w⟩ := general hd (by linarith) hr
  refine ⟨T*(R+(j+1)),C,hC,?_⟩
  have lim : Tendsto (fun n : ℕ => logN j n) atTop atTop :=
    (diverges j).comp tendsto_natCast_atTop_atTop
  have lg : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
    (diverges 2).comp tendsto_natCast_atTop_atTop
  filter_upwards [w,lim.eventually (eventually_ge_atTop 1),
    lg.eventually (eventually_ge_atTop 1), tendsto_natCast_atTop_atTop.eventually (log_steps j)]
    with n f hl hlg hk
  intro nz J hJ rows cols h
  apply f J hJ _ _ hl (by omega)
  apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (prescribed_card rows cols))
    (show 0 ≤ horizon n by unfold horizon;linarith))
  rw [Nat.cast_add,horizon]
  rcases h with rfl|⟨a,b⟩
  · change _ ≤ 8*n*log (log n)
    have le (u : Finset (Fin n)) : (u.card:ℝ) ≤ n := by
      exact_mod_cast (show u.card ≤ n from (card_le_univ _).trans (by simp))
    linarith only [mul_le_mul_of_nonneg_left (add_le_add (le rows) (le cols))
      (show 0 ≤ log (log n) by linarith)]
  have hp : 0 < log (log n) := by linarith
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add a b) (by positivity))
  have eq : 4*log (log n)*((n:ℝ)/(log (log n))^2+n/(log (log n))^2) =
      8*n/log (log n) := by field_simp;ring
  rw [eq]
  exact le_trans (div_le_self (by positivity) hlg) (le_mul_of_one_le_right (by positivity) hl)

theorem rational12 (hd : 0<δ) (hd1 : δ<1/4) (hr : 0<ρ) (hr1 : ρ<1)
    {j : ℕ} (hj : 2≤j) :
    ∃ (r : ℕ) (C : ℝ), 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D,
      ∀ rows cols : Finset (Fin n),
      (j=2 ∨ ((rows.card:ℝ) ≤ n/(log (log n))^2 ∧ (cols.card:ℝ) ≤ n/(log (log n))^2)) →
      Solves n D r (C*n*logN j n) ρ (fun A x => Hybrid δ rows cols (realGame A) x) := by
  obtain ⟨r,C,hC,w⟩ := lemma12 (δ:=δ/2) (by positivity) (by linarith) hr hr1 hj
  obtain ⟨J,hJ,fit⟩ := grid_size (by positivity : 0 < δ/2)
  refine ⟨r,C,hC,?_⟩
  have lim : Tendsto (fun n : ℕ => logN j n) atTop atTop :=
    (diverges j).comp tendsto_natCast_atTop_atTop
  filter_upwards [w,lim.eventually (eventually_gt_atTop 0)] with n f g
  intro nz D rows cols h
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  exact (f J hJ rows cols h).toHybrid (by positivity) hJ (by linarith) D

theorem upper13 (hs : 0<s) (hs1 : s<1) :
    ∃ C : ℝ, 1≤C ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D q, C≤q → q≤n →
      ∃ R, Limited n D .value s R (n*q) ∧ (R:ℝ) ≤ C*(depth n q :ℝ) := by
  obtain ⟨T,R,A,ha,w⟩ := general (δ:=s/4) (ρ:=1/8) (by positivity) (by linarith) (by norm_num)
  let B := max 1 A
  let L := R + RoundBudget.star B + 2
  let C := max B (T*(L+1:ℝ))
  have b : 1≤B := le_max_left _ _
  have bc : B≤C := le_max_left _ _
  have bp : 0<B := by linarith
  obtain ⟨J,hJ,fit⟩ := grid_size (by positivity : 0 < s/4)
  refine ⟨C,b.trans bc,?_⟩
  filter_upwards [w] with n f
  intro nz D q hq hn
  have qp : 0<q := by linarith
  let g := q/B
  have hg : 1≤g := (one_le_div bp).mpr (bc.trans hq)
  have gp : 0<g := by linarith
  have eq : B*g=q := by unfold g;field_simp
  have lt := star_factor b hg
  rw [eq] at lt
  let k := depth n q + RoundBudget.star B + 2
  have steps : RoundBudget.star n < RoundBudget.star g + k := by
    unfold k depth;omega
  have y := f J hJ g k hg steps ∅ ∅ (by simp [prescribed];positivity)
  have cost : A*n*g ≤ n*q := by
    rw [mul_comm A, mul_assoc, ←eq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) gp.le)
      (Nat.cast_nonneg _)
  have z := y.mono cost le_rfl (S:=fun (a : Grid n J) x => Hybrid (s/4) ∅ ∅
    (realGame (board a)) x) (fun _ _ => id)
  have val := z.map (fun x => x.lo) (S:=fun (a : Grid n J) (x : ℝ) =>
    |x-Paper01.Upper.IntervalSolver.gameValue (realGame (board a))| ≤ s/4) (fun _ _ h => h.1)
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  refine ⟨_,val.toValue (by positivity) hJ (by linarith) D,?_⟩
  have dp : 1≤depth n q := by
    have := star_mono hn
    unfold depth;omega
  have rr : R+k=L+depth n q := by unfold k L;omega
  rw [rr,Nat.cast_mul,Nat.cast_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right B (T*(L+1:ℝ))) (Nat.cast_nonneg _))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ)≤depth n q by exact_mod_cast dp)
    (Nat.cast_nonneg L)]

#print axioms lemma12
#print axioms rational12
#print axioms upper13
end
end Review

