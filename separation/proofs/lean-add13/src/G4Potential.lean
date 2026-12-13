import G4Average
import G4Update

/-! A single potential bounds all deviations of the *actual output*.  The
    correction in its exponent is proportional to the number of blocks left. -/
namespace Review.Manuscript.Observed
open Paper01 Paper01.PathCollision Complexity Batch2 Finset
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver BinaryReduction.WholeWindow
open Real Filter
open scoped Classical
noncomputable section
variable {n b : ℕ} [NeZero n] {s ρ : ℝ}

variable {η : ℝ} {p : Actions n}

def pot (M : Loss n) (p : Actions n) (l : List (Actions n)) (s η : ℝ)
    (t : ℕ) (i j : Fin n) :=
  (p.1.val i * p.2.val j)⁻¹ * exp (η * (gain M l i j -
    ((l.length:ℝ)+t)*s) + (t:ℝ)*64*η^2)

def budget (M : Loss n) (p : Actions n) (l : List (Actions n)) (s η : ℝ) (t : ℕ) :=
  ∑ i, ∑ j, pot M p l s η t i j

omit [NeZero n] in
theorem pot_step {ι : Type} [Fintype ι] (P : ι → ℝ) (hP : Prob P)
    (M : Loss n) (l : List (Actions n)) (u v : ι → Fin n → ℝ)
    (hp : Interior p) (he : 0<η) (hs : η ≤ 1/16)
    (hu : ∀ a i, |u a i| ≤ 1) (hv : ∀ a j, |v a j| ≤ 1)
    (eu : ∀ i, E P (fun a => u a i) = E p.2.val (M i))
    (ev : ∀ j, E P (fun a => v a j) = E p.1.val (fun i => M i j))
    (s : ℝ) (t : ℕ) (i j : Fin n) :
    E P (fun a => pot M (update p η (u a) (v a)) (p::l) s η t i j) ≤
      pot M p l s η (t+1) i j := by
  let X := η * (gain M (p::l) i j - (((p::l).length:ℝ)+t)*s) + (t:ℝ)*64*η^2
  let B := (p.1.val i * p.2.val j)⁻¹
  have hb : 0 ≤ B := inv_nonneg.mpr (mul_nonneg (hp i).1.le (hp j).2.le)
  let g := fun a => u a i - E p.1.val (u a) + E p.2.val (v a) - v a j
  have eg : E P g = -adv M p i j := linear_adv P p M u v eu ev i j
  refine le_trans (b := E P (fun a => exp X * (B * (1+η*g a+64*η^2)))) ?_ ?_
  · apply E_mono hP
    intro a
    rw [mul_comm (exp X)]
    exact mul_le_mul_of_nonneg_right (update_inv hp he hs (hu a) (hv a) i j) (exp_pos X).le
  rw [E_mul,E_mul,E_add,E_add,E_const hP,E_mul,eg,E_const hP]
  have le : 1+η*(-adv M p i j)+64*η^2 ≤ exp (-η*adv M p i j+64*η^2) := by
    linarith only [add_one_le_exp (-η*adv M p i j+64*η^2)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le hb)
    (exp_pos X).le).trans_eq ?_
  rw [mul_left_comm,← exp_add]
  unfold pot B X
  rw [gain_cons,List.length_cons,Nat.cast_succ,Nat.cast_succ]
  congr 2
  ring

theorem terminal (M : Loss n) (l : List (Actions n)) (h : l ≠ []) (hp : Interior p)
    (he : 0<η) (s : ℝ) :
    1 - (if gap M (average l h) ≤ s then 1 else 0) ≤ budget M p l s η 0 := by
  have pos (i j : Fin n) : 0 ≤ pot M p l s η 0 i j :=
    mul_nonneg (inv_nonneg.mpr (mul_nonneg (hp i).1.le (hp j).2.le)) (exp_pos _).le
  split
  · rw [sub_self]
    exact sum_nonneg (fun i _ => sum_nonneg fun j _ => pos i j)
  next bad =>
    rw [sub_zero]
    obtain ⟨i,j,eq⟩ := witness M l h
    have large : l.length*s ≤ gain M l i j := by
      rw [←eq]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge bad) (Nat.cast_nonneg _)
    have bd (x : Mix (Fin n)) (a : Fin n) : x.val a ≤ 1 :=
      (single_le_sum (f:=x.val) (fun k _ => x.property.1 k) (mem_univ a)).trans_eq x.property.2
    have one : 1 ≤ (p.1.val i * p.2.val j)⁻¹ := by
      rw [le_inv_comm₀ zero_lt_one (mul_pos (hp i).1 (hp j).2),inv_one]
      exact (mul_le_mul (bd p.1 i) (bd p.2 j) (hp j).2.le zero_le_one).trans_eq (one_mul _)
    have w : 1 ≤ pot M p l s η 0 i j := by
      unfold pot
      apply one_le_mul_of_one_le_of_one_le one
      rw [one_le_exp_iff]
      simp only [Nat.cast_zero,zero_mul,add_zero]
      exact mul_nonneg he.le (sub_nonneg.mpr large)
    exact w.trans ((single_le_sum (f:=pot M p l s η 0 i) (fun k _ => pos i k)
      (mem_univ j)).trans (single_le_sum (f:=fun k => ∑ z, pot M p l s η 0 k z)
        (fun k _ => sum_nonneg (fun z _ => pos k z)) (mem_univ i)))

#print axioms pot_step
#print axioms terminal
end
end Review.Manuscript.Observed
