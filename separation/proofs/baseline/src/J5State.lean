import J5Phase
import J5Ghost
namespace J5Hard
open Matched J5Hull Finset Real
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] [Nonempty J] {k n N : ℕ}

abbrev State (k : ℕ) (J : Type) := Fin k → Phase J

def S (z : Hidden k J) := ∑ i, rad (z i).2
def negS (z : Hidden k J) := max (-(S z)) 0
def posS (z : Hidden k J) := max (S z) 0

def mu (D : State k J) := ∑ i, (D i).status
def fee (D : State k J) := ∑ i, (D i).debt
def law (D : State k J) := Law.joint (fun i => (D i).law)
def base (k : ℕ) (J : Type) [Fintype J] [Nonempty J] : State k J :=
  fun _ => .unknown univ univ_nonempty

theorem clean : mu (base k J) = 0 ∧ fee (base k J) = 0 := by
  simp [mu,fee,base,Phase.status,Phase.debt,width]

theorem non (D : State k J) : 0 ≤ fee D := sum_nonneg fun _ _ => Phase.nn _

omit [Nonempty J] in
theorem coord (D : State k J) (i : Fin k) (f : Block J → ℝ) :
    (law D).E (fun z => f (z i)) = (D i).law.E f := by
  unfold law
  rw [Law.fresh _ i]
  simp only [Function.update_self,Law.const]

omit [Nonempty J] in
theorem mean (D : State k J) : (law D).E S = mu D := by
  unfold S
  rw [Law.sumE (law D) (fun i z => rad (z i).2)]
  exact sum_congr rfl (fun i _ => (coord D i (fun b => rad b.2)).trans (Phase.avg _))

def replace (D : State k J) (i : Fin k) (d : Phase J) := Function.update D i d
omit [Nonempty J] in
theorem splitLaw (D : State k J) (i : Fin k) (d : Phase J) (F : Hidden k J → ℝ) :
    (law (replace D i d)).E F =
      d.law.E (fun b => (law D).E (fun z => F (Function.update z i b))) := by
  have eq : (fun j => (replace D i d j).law) =
      Function.update (fun j => (D j).law) i d.law := by
    funext j;by_cases h : j=i <;> simp [replace,h]
  rw [law,eq,Law.resample]
  exact swapE (law D) d.law (fun z b => F (Function.update z i b))

omit [Nonempty J] [Fintype J] in
theorem replaceSum (D : State k J) (i : Fin k) (d : Phase J) (f : Phase J → ℝ) :
    (∑ j, f (replace D i d j)) = (∑ j, f (D j)) - f (D i) + f d := by
  rw [←sum_erase_add _ _ (mem_univ i),←sum_erase_add univ (fun j => f (D j)) (mem_univ i)]
  rw [add_sub_cancel_right,show replace D i d i = d by simp [replace]]
  congr 1
  exact sum_congr rfl (fun j hj => by simp [replace,(mem_erase.mp hj).1])

def cap (D : State k J) (η l : ℝ) := η^2/4 + (mu D)^2 + fee D + 2*l/width J

theorem one (D : State k J) (i : Fin k) (j : J) (F : Hidden k J → ℝ) (η l : ℝ)
    (h : ∀ D' : State k J, (D' i).Certain j →
      (law D').E F ≤ cap D' η (l-1)) :
    (law D).E F ≤ cap D η l := by
  let f (b : Block J) := (law D).E (fun z => F (Function.update z i b))
  let m := mu D - (D i).status
  let a := η^2/4 + (fee D - (D i).debt) + 2*(l-1)/width J
  have u (d : Phase J) (hd : d.Certain j) : d.law.E f ≤ (m+d.status)^2+d.debt+a := by
    have hh := h (replace D i d) (by simpa [replace] using hd)
    rw [splitLaw,cap,mu,fee,replaceSum,replaceSum] at hh
    exact hh.trans_eq (by unfold m a mu fee;ring)
  have v := Phase.peel (D i) j f m a u
  have eq : (law D).E F = (D i).law.E f := by
    have e : replace D i (D i) = D := by simp [replace]
    exact (congrArg (fun z => (law z).E F) e.symm).trans (splitLaw ..)
  rw [eq]
  exact v.trans_eq (by unfold m a cap;ring)

omit [Nonempty J] in
theorem certain {D : State k J} {i : Fin k} {j : J} (h : (D i).Certain j) :
    ∃ x, ∀ z, 0 < (law D).wt z → observe j (z i) = x := by
  obtain ⟨x,hx⟩ := h
  refine ⟨x,fun z hz => hx _ ?_⟩
  by_contra! bad
  have e := le_antisymm bad ((D i).law.nn _)
  change 0 < ∏ k, (D k).law.wt (z k) at hz
  rw [prod_eq_zero (mem_univ i) e] at hz
  exact lt_irrefl _ hz

#print axioms one
end
end J5Hard