import SingleLog.PrivateTape
import Mathlib.Data.Fintype.Perm

/-! A private uniform permutation chooses the first available labelled ticket.
The same ballot can be replayed after discarding any set of losing tickets. -/
namespace Paper01.SingleLog.PermTicketLaw
open Finset
open scoped BigOperators
open PrivateTape
noncomputable section

variable {A : Type*} [Fintype A]

/-- A permutation assigns distinct priority ranks to the entire ticket universe. -/
def rank (p : Equiv.Perm A) (x : A) : Fin (Fintype.card A) :=
  Fintype.equivFin A (p x)

def first (s : Finset A) (hs : s.Nonempty) (p : Equiv.Perm A) : s :=
  let witness := s.exists_min_image (rank p) hs
  ⟨witness.choose, witness.choose_spec.1⟩

theorem first_le (s : Finset A) (hs : s.Nonempty) (p : Equiv.Perm A) (x : s) :
    rank p (first s hs p) ≤ rank p x :=
  (s.exists_min_image (rank p) hs).choose_spec.2 x x.property

theorem first_eq_of_le (s : Finset A) (hs : s.Nonempty) (p : Equiv.Perm A) (x : s)
    (hx : ∀ y : s, rank p x ≤ rank p y) : first s hs p = x :=
  Subtype.ext <| p.injective <| (Fintype.equivFin A).injective <|
    le_antisymm (first_le s hs p x) (hx _)

theorem first_subset (s t : Finset A) (hs : s.Nonempty) (ht : t.Nonempty)
    (p : Equiv.Perm A) (hts : t ⊆ s) (hkeep : (first s hs p : A) ∈ t) :
    (first t ht p : A) = first s hs p :=
  congrArg Subtype.val (first_eq_of_le t ht p ⟨_, hkeep⟩ fun y =>
    first_le s hs p ⟨_, hts y.property⟩)

variable [DecidableEq A]

private def transpose (a b : A) : Equiv.Perm (Equiv.Perm A) :=
  { toFun p := (Equiv.swap a b).trans p
    invFun p := (Equiv.swap a b).trans p
    left_inv p := by ext x; simp
    right_inv p := by ext x; simp }

omit [Fintype A] in
private theorem swap_mem {s : Finset A} (a b x : s) : Equiv.swap (a:A) b x ∈ s := by
  rw [Equiv.swap_apply_def]
  split
  · exact b.property
  · split
    · exact a.property
    · exact x.property

private theorem first_transpose (s : Finset A) (hs : s.Nonempty) (a b : s)
    (p : Equiv.Perm A) (h : first s hs p = a) :
    first s hs (transpose (a:A) b p) = b := by
  apply first_eq_of_le
  intro y
  have hh := first_le s hs p ⟨_, swap_mem a b y⟩
  rw [h] at hh
  simpa [transpose, rank] using hh

private theorem uniform_from_equal_mass {U V : Type*} [Fintype U] [Nonempty U]
    [Fintype V] [Nonempty V] [DecidableEq V] (g : U → V)
    (h : ∀ x y : V, (∑ u, if g u = x then (1:ℝ) else 0) =
      ∑ u, if g u = y then (1:ℝ) else 0) (f : V → ℝ) :
    uniform (fun u => f (g u)) = uniform f := by
  classical
  let z : V := Classical.arbitrary V
  let m : ℝ := ∑ u, if g u = z then (1:ℝ) else 0
  have reindex (v : V → ℝ) : (∑ u, v (g u)) = (∑ x, v x) * m := by
    calc
      (∑ u, v (g u)) = ∑ u, ∑ x, v x * (if g u = x then (1:ℝ) else 0) := by
        simp [mul_ite]
      _ = ∑ x, v x * ∑ u, (if g u = x then (1:ℝ) else 0) := by
        rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
      _ = (∑ x, v x) * m := by simp_rw [h _ z]; rw [sum_mul]
  have card_eq := reindex (fun _ => 1)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at card_eq
  have hU : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hV : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold uniform
  rw [reindex]
  apply (div_eq_div_iff hU hV).2
  rw [card_eq]
  ring

/-- Exact pushforward: every available ticket has the same mass, even when
the unavailable tickets remain in the permutation. -/
theorem first_uniform (s : Finset A) (hs : s.Nonempty) (f : s → ℝ) :
    uniform (fun p : Equiv.Perm A => f (first s hs p)) = uniform f := by
  classical
  let _ : Nonempty s := ⟨⟨hs.choose, hs.choose_spec⟩⟩
  apply uniform_from_equal_mass
  intro x y
  let e := transpose (x:A) y
  have invol (p : Equiv.Perm A) : e (e p) = p := (e.left_inv p)
  have eq_iff (p : Equiv.Perm A) : first s hs (e p) = y ↔ first s hs p = x := by
    constructor
    · intro hy
      have h := first_transpose s hs y x (e p) hy
      rw [show transpose (y:A) x = e by simp [e, transpose, Equiv.swap_comm (y:A) x]] at h
      simpa only [invol] using h
    · exact first_transpose s hs x y p
  simpa only [eq_iff] using Equiv.sum_comp e (fun p =>
    if first s hs p = y then (1:ℝ) else 0)

#print axioms first_uniform
#print axioms first_subset
end
end Paper01.SingleLog.PermTicketLaw
