import Batch2Posterior
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Elementary finite random tapes with resampling at a single coordinate. -/
namespace Batch2.Lot
open Finset
open scoped Classical
noncomputable section
variable {A D I : Type} [Fintype A] [Fintype D] [Fintype I]

def joint (p : A → ℝ) (q : A → D → ℝ) (x : A × D) := p x.1 * q x.1 x.2

theorem joint_prob {p : A → ℝ} {q : A → D → ℝ}
    (hp : Prob p) (hq : ∀ a, Prob (q a)) : Prob (joint p q) := by
  refine ⟨fun x => mul_nonneg (hp.1 _) ((hq _).1 _),?_⟩
  rw [Fintype.sum_prod_type]
  simp only [joint,← mul_sum,fun a => (hq a).2,mul_one,hp.2]

theorem split (p : A → ℝ) (q : A → D → ℝ) (f : A × D → ℝ) :
    E (joint p q) f = E p (fun a => E (q a) (fun d => f (a,d))) := by
  simp only [E,Fintype.sum_prod_type,joint,mul_sum,mul_assoc]

def family (p : I → A → ℝ) (x : I → A) := ∏ i, p i (x i)

variable [DecidableEq I]

theorem family_prob {p : I → A → ℝ} (hp : ∀ i, Prob (p i)) :
    Prob (family p) := by
  refine ⟨fun x => prod_nonneg (fun i _ => (hp i).1 _),?_⟩
  unfold family
  rw [← Fintype.prod_sum]
  simp [fun i => (hp i).2]

def twist (i : I) (x : (I → A) × A) : (I → A) × A :=
  (Function.update x.1 i x.2,x.1 i)

omit [Fintype A] [Fintype I] in
theorem undo (i : I) : Function.Involutive (twist (A:=A) i) := by
  rintro ⟨x,a⟩
  simp [twist]

omit [Fintype A] in
theorem unit_mass (p : I → A → ℝ) (x : I → A) (a : A) (i : I) :
    family p (Function.update x i a) * p i (x i) = family p x * p i a := by
  have step (y : I → A) : family p y = p i (y i) * ∏ j ∈ univ.erase i, p j (y j) :=
    (mul_prod_erase _ _ (mem_univ _)).symm
  have eq : (∏ j ∈ univ.erase i, p j (Function.update x i a j)) =
      ∏ j ∈ univ.erase i, p j (x j) := by
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [step,step x,eq,Function.update_self]
  ring

theorem resample {p : I → A → ℝ} (hp : ∀ i, Prob (p i)) (i : I)
    (f : (I → A) → ℝ) :
    E (family p) f = E (family p) (fun x => E (p i) (fun a => f (Function.update x i a))) := by
  let r := joint (family p) (fun _ => p i)
  let g := fun y : (I → A) × A => r y * f y.1
  have e : E r (fun y => f y.1) = E r (fun y => f (twist i y).1) := by
    change (∑ y, g y) = _
    rw [← Equiv.sum_comp (undo (A:=A) i).toPerm g]
    apply sum_congr rfl
    rintro ⟨x,a⟩ _
    change family p (Function.update x i a) * p i (x i) * _ =
      family p x * p i a * _
    rw [unit_mass]
    rfl
  unfold r at e
  rw [split,split] at e
  simp only [E_const (hp i),twist] at e
  exact e

theorem coordinate {p : I → A → ℝ} (hp : ∀ i, Prob (p i)) (i : I) (f : A → ℝ) :
    E (family p) (fun x => f (x i)) = E (p i) f := by
  rw [resample hp i]
  simp only [Function.update_self,E_const (family_prob hp)]

omit [Fintype A] [DecidableEq I] in
theorem pos_coord {p : I → A → ℝ} (hn : ∀ i a, 0 ≤ p i a) {x : I → A}
    (h : 0 < family p x) (i : I) : 0 < p i (x i) := by
  refine (hn i _).lt_of_ne ?_
  intro e
  exact h.ne' (prod_eq_zero (mem_univ i) e.symm)

abbrev Pos (p : A → ℝ) := {a : A // 0 < p a}
def positive (p : A → ℝ) (x : Pos p) := p x.val

theorem pos_E {p : A → ℝ} (hp : Prob p) (f : A → ℝ) :
    E (positive p) (fun x => f x.val) = E p f := by
  have h := Fintype.sum_subtype_add_sum_subtype (fun a => 0 < p a) (fun a => p a * f a)
  have z : (∑ a : {a : A // ¬0 < p a}, p a.val * f a.val) = 0 := by
    apply sum_eq_zero
    intro a _
    rw [le_antisymm (le_of_not_gt a.property) (hp.1 _),zero_mul]
  rw [z,add_zero] at h
  exact h

theorem pos_prob {p : A → ℝ} (hp : Prob p) : Prob (positive p) := by
  refine ⟨fun x => x.property.le,?_⟩
  simpa [E] using (pos_E hp (fun _ => 1)).trans (E_const hp 1)

#print axioms resample
#print axioms pos_E
#print axioms pos_prob
end
end Batch2.Lot

