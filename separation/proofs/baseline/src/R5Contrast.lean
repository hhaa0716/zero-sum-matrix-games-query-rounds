import R5Plant

namespace RoundBudget
open Matched Real Finset Paper01 Paper01.FirstReadNormalForm Paper01.Adaptive
open scoped Classical
noncomputable section
variable {n R : ℕ} {s p q : ℝ}

open Paper01.Upper.IntervalSolver
def highRow (p : ℝ) (i : Fin n) (A : Board n) :=
  0 ≤ ∑ j, (table A i j - 2*p)

theorem tailRow (hp : 0 < p) (hu : p ≤ 1/2) (i : Fin n) :
    (weak n p).E (fun A => flag (highRow p i A)) ≤ exp (-((n:ℝ)*(p^2/8))) := by
  let u : Row n := fun _ => 2*p-1
  let a : Marks n := fun _ => true
  have eq (c) : probBit u a c = p := by simp [probBit,u,a]
  have en : bits u a = weak n p := by simp [bits,weak,eq]
  have t := threshold u a (fun j => (i,j)) (fun _ _ e => (Prod.mk.inj e).2)
    (fun _ => True) (fun b => val b - 2*p) hp
    (fun j _ => by rw [eq];exact upperBit (d:=2*p) hp.le (by linarith) hp (by linarith) (by linarith) (by linarith))
  rw [en] at t
  simpa [tilt,highRow,table,←exp_nat_mul] using t

theorem weakTail [NeZero n] (hp : 0 < p) (hu : p ≤ 1/2) :
    (weak n p).E (fun A => flag (2*p < value A)) ≤ (n:ℝ)*exp (-((n:ℝ)*(p^2/8))) := by
  have line := (weak n p).union (highRow p) (tailRow hp hu)
  rw [Fintype.card_fin] at line
  apply le_trans _ line
  apply Law.mono
  intro A
  apply bad_of
  intro h
  obtain ⟨y,hy⟩ := normalized (fun _ => True) (fun i j => table A i j - 2*p)
    (fun i => by simp only [if_true]; exact lt_of_not_ge (fun e => h ⟨i,e⟩))
  apply not_lt_of_ge
  apply (bounds_value (y:=y) (bounds01 A y).1 ?_).2
  intro i
  have e := hy i
  dsimp only [mean] at e
  simp only [mul_sub,sum_sub_distrib,←sum_mul,y.property.2,one_mul] at e
  exact sub_nonpos.mp e

theorem smallTail [NeZero n] (hp : 0 < p) (hu : p ≤ 1/2)
    (hn : 8192 ≤ (n:ℝ)*p^4) :
    (weak n p).E (fun A => flag (2*p < value A)) ≤ 1/32 := by
  apply le_trans (weakTail hp hu)
  let a := (n:ℝ)*(p^2/8)/2
  have h : a ≤ exp a := by linarith [add_one_le_exp a]
  have b := pow_le_pow_left₀ (by unfold a;positivity : 0 ≤ a) h 2
  rw [sq (exp _),← exp_add,show a+a = (n:ℝ)*(p^2/8) by unfold a;ring] at b
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  unfold a at b
  linarith only [b,mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α:=ℝ) n)]

theorem strongRow (i : Fin n) (A : Board n) (h : 0 < (plant p i).wt A) :
    1 ≤ value A := by
  have e (j) : A (i,j) = true := by
    by_contra f
    have z : (plant p i).wt A = 0 := by
      unfold plant change Law.joint
      exact prod_eq_zero (mem_univ (i,j)) (by simp [coin,f])
    exact h.ne' z
  apply (bounds_value (x:=pureRow i) ?_ (bounds01 A (pureRow i)).2).1
  intro j
  simp [mean,table,pureRow,e]
  simp [Matched.val]

#print axioms weakTail
#print axioms smallTail
#print axioms strongRow
end
end RoundBudget

