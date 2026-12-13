import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Weighted finite expectation, Bernoulli products and the independence
of a coordinate from functions of the remaining coordinates. -/
namespace Edge2
open Finset
noncomputable section
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Row (n : ℕ) := Fin n → Bool
abbrev Board (m n : ℕ) := Fin m → Row n
def bit (b : Bool) : ℝ := if b then 1 else 0
def atom (r : ℝ) (b : Bool) : ℝ := if b then r else 1-r
def flag (P : Prop) : ℝ := by classical exact if P then 1 else 0
theorem flag_yes {P : Prop} (h : P) : flag P = 1 := by simp [flag,h]
theorem flag_no {P : Prop} (h : ¬P) : flag P = 0 := by simp [flag,h]
theorem flag_nn (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num
theorem flag_le (P : Prop) : flag P ≤ 1 := by unfold flag; split <;> norm_num

variable {α : Type} [Fintype α] {m n : ℕ}
def E (P f : α → ℝ) : ℝ := ∑ x, P x * f x
def Dist (P : α → ℝ) := (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1
theorem Dist.mono {P : α → ℝ} (h : Dist P) {f g : α → ℝ} (le : ∀ x, f x ≤ g x) :
    E P f ≤ E P g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (le x) (h.1 x)
theorem Dist.nn {P : α → ℝ} (h : Dist P) {f : α → ℝ} (le : ∀ x, 0 ≤ f x) :
    0 ≤ E P f := sum_nonneg fun x _ => mul_nonneg (h.1 x) (le x)
theorem Dist.const {P : α → ℝ} (h : Dist P) (c : ℝ) : E P (fun _ => c) = c := by
  rw [E,← sum_mul,h.2,one_mul]
theorem E_add (P f g : α → ℝ) : E P (fun x => f x+g x) = E P f + E P g := by
  simp only [E,mul_add,sum_add_distrib]
theorem E_sub (P f g : α → ℝ) : E P (fun x => f x-g x) = E P f - E P g := by
  simp only [E,mul_sub,sum_sub_distrib]
theorem E_scale (P : α → ℝ) (c : ℝ) (f : α → ℝ) :
    E P (fun x => c*f x) = c * E P f := by
  rw [E,E,mul_sum]
  exact sum_congr rfl (fun x _ => by ring)
theorem E_congr (P : α → ℝ) {f g : α → ℝ} (h : ∀ x, f x = g x) :
    E P f = E P g := congrArg (E P) (funext h)

def product (P : Fin m → α → ℝ) (x : Fin m → α) := ∏ i, P i (x i)
theorem productDist {P : Fin m → α → ℝ} (h : ∀ i, Dist (P i)) : Dist (product P) := by
  refine ⟨fun x => prod_nonneg (fun i _ => (h i).1 _),?_⟩
  unfold product
  rw [← Fintype.prod_sum P]
  simp only [fun i => (h i).2,prod_const_one]
theorem productE (P f : Fin m → α → ℝ) :
    E (product P) (product f) = ∏ i, E (P i) (f i) := by
  unfold E product
  rw [Fintype.prod_sum (fun i x => P i x * f i x)]
  exact sum_congr rfl (fun x _ => (prod_mul_distrib).symm)

def bits (r : Vec n) : Row n → ℝ := product (fun j => atom (r j))
def Valid (r : ℝ) := 0 ≤ r ∧ r ≤ 1
theorem atomDist {r : ℝ} (h : Valid r) : Dist (atom r) := by
  constructor
  · intro b
    cases b <;> simp [atom,h.1,h.2]
  · simp [atom]
theorem bitsDist {r : Vec n} (h : ∀ i, Valid (r i)) : Dist (bits r) :=
  productDist (fun i => atomDist (h i))

def toggle (j : Fin n) (x : Row n) := Function.update x j (!x j)
theorem toggle_twice (j : Fin n) : Function.Involutive (toggle j) := by
  intro x
  funext k
  by_cases h : k=j
  · subst k; simp [toggle]
  · simp [toggle,h]
def independentOf (j : Fin n) (g : Row n → ℝ) := ∀ x, g (toggle j x) = g x

theorem independent (r : Vec n) (j : Fin n) (f : Bool → ℝ) {g : Row n → ℝ}
    (hg : independentOf j g) :
    E (bits r) (fun x => f (x j)*g x) = E (atom (r j)) f * E (bits r) g := by
  let a := E (atom (r j)) f
  let F (x : Row n) := bits r x * ((f (x j)-a)*g x)
  have cancel (x : Row n) : F (toggle j x) = - F x := by
    have eq : ∏ i ∈ univ.erase j, atom (r i) (toggle j x i) =
        ∏ i ∈ univ.erase j, atom (r i) (x i) := by
      apply prod_congr rfl
      intro i hi
      rw [toggle,Function.update_of_ne (mem_erase.mp hi).1]
    unfold F
    rw [hg]
    unfold bits product
    rw [← prod_erase_mul _ (fun i => atom (r i) (toggle j x i)) (mem_univ j),
        ← prod_erase_mul _ (fun i => atom (r i) (x i)) (mem_univ j),eq]
    simp only [toggle,Function.update_self]
    cases hx : x j <;> simp [a,E,atom] <;> ring
  have e : ∑ x, F (toggle j x) = ∑ x, F x :=
    Equiv.sum_comp (Function.Involutive.toPerm _ (toggle_twice j)) _
  simp only [cancel,sum_neg_distrib] at e
  have z : E (bits r) (fun x => (f (x j)-a)*g x) = 0 := by
    change ∑ x, F x = 0
    linarith
  simp only [sub_mul,E_sub,E_scale] at z
  exact sub_eq_zero.mp z

#print axioms independent
#print axioms productE
end
end Edge2
