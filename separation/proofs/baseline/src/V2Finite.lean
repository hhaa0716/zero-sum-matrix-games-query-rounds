import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Matched
open Finset Real
noncomputable section
variable {ι α : Type} [Fintype α] [Fintype ι]

structure Law (α : Type) [Fintype α] where
  wt : α → ℝ
  nn : ∀ a, 0 ≤ wt a
  norm : ∑ a, wt a = 1

namespace Law

def E (p : Law α) (f : α → ℝ) := ∑ x, p.wt x * f x

theorem mono (p : Law α) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : p.E f ≤ p.E g :=
  sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (h a) (p.nn a))

@[simp] theorem const (p : Law α) (c : ℝ) : p.E (fun _ => c) = c := by
  rw [E,← sum_mul,p.norm,one_mul]

theorem sub (p : Law α) (f g : α → ℝ) : p.E f - p.E g = p.E (fun a => f a-g a) := by
  simp only [E,mul_sub,sum_sub_distrib]

theorem add (p : Law α) (f g : α → ℝ) : p.E (fun a => f a+g a) = p.E f + p.E g := by
  simp only [E,mul_add,sum_add_distrib]

theorem smul (p : Law α) (c : ℝ) (f : α → ℝ) :
    p.E (fun a => c*f a) = c*p.E f := by
  simp only [E,Finset.mul_sum]
  exact sum_congr rfl (fun a _ => by ring)

theorem absolute (p : Law α) {f g : α → ℝ} {B : ℝ} (h : ∀ a, |f a - g a| ≤ B) :
    |p.E f-p.E g| ≤ B := by
  rw [sub,E]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (p.const B).le
  exact sum_le_sum fun a _ => by
    rw [abs_mul,abs_of_nonneg (p.nn a)]
    exact mul_le_mul_of_nonneg_left (h a) (p.nn a)

variable [DecidableEq ι]

def joint (p : ι → Law α) : Law (ι → α) where
  wt a := ∏ i, (p i).wt (a i)
  nn a := prod_nonneg fun i _ => (p i).nn (a i)
  norm := by
    rw [← Fintype.prod_sum (fun i a => (p i).wt a)]
    simp [Law.norm]

theorem independent (p : ι → Law α) (f : ι → α → ℝ) :
    (joint p).E (fun a => ∏ i, f i (a i)) = ∏ i, (p i).E (f i) := by
  unfold E
  rw [Fintype.prod_sum (fun i a => (p i).wt a * f i a)]
  simp [joint,prod_mul_distrib]

private def changeAt (i : ι) (v : (ι → α) × α) : (ι → α) × α :=
  (Function.update v.1 i v.2, v.1 i)

omit [Fintype α] [Fintype ι] in
private theorem twice (i : ι) : Function.Involutive (changeAt (α:=α) i) := by
  rintro ⟨a,b⟩
  simp [changeAt]

theorem resample (p : ι → Law α) (i : ι) (q : Law α) (f : (ι → α) → ℝ) :
    (joint (Function.update p i q)).E f =
      (joint p).E (fun a => q.E fun b => f (Function.update a i b)) := by
  let p' := Function.update p i q
  let g (v : (ι → α) × α) := (joint p').wt v.1 * f v.1 * (p i).wt v.2
  calc
    _ = ∑ v, g v := by
      rw [Fintype.sum_prod_type]
      simp only [g,← mul_sum,(p i).norm,mul_one]
      rfl
    _ = ∑ v, g (changeAt i v) := (Equiv.sum_comp (twice i).toPerm g).symm
    _ = _ := by
      rw [Fintype.sum_prod_type,E]
      apply sum_congr rfl
      intro a _
      rw [E,mul_sum]
      apply sum_congr rfl
      intro b _
      have id : (joint p').wt (Function.update a i b) * (p i).wt (a i) =
          (joint p).wt a * q.wt b := by
        change (∏ j, (p' j).wt (Function.update a i b j)) * _ =
          (∏ j, (p j).wt (a j)) * _
        rw [← prod_erase_mul _ (fun j => (p' j).wt (Function.update a i b j)) (mem_univ i),
          ← prod_erase_mul _ (fun j => (p j).wt (a j)) (mem_univ i)]
        have same : (∏ j ∈ univ.erase i, (p' j).wt (Function.update a i b j)) =
            ∏ j ∈ univ.erase i, (p j).wt (a j) := by
          refine prod_congr rfl ?_
          intro j hj
          simp [p', (mem_erase.mp hj).1]
        rw [same,Function.update_self,show p' i = q from Function.update_self ..]
        ring
      dsimp [g,changeAt]
      rw [mul_right_comm,id,mul_assoc]

theorem fresh (p : ι → Law α) (i : ι) (f : (ι → α) → ℝ) :
    (joint p).E f =
    (joint p).E (fun a => (p i).E fun b => f (Function.update a i b)) := by
  simpa using resample p i (p i) f

#print axioms resample
#print axioms independent
end Law
end
end Matched

