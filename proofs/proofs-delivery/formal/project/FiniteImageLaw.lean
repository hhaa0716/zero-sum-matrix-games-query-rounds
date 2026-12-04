import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Real.Basic

/-! Push finite branch laws through a deterministic observation map. Values
having several preimages collect all associated path weights. -/
namespace Paper01.Upper.FiniteImageLaw
open Finset
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y]

noncomputable def mass (p : X → ℝ) (f : X → Y) (y : Y) : ℝ :=
  ∑ x, if f x = y then p x else 0

omit [Fintype Y] in
theorem nonneg (p : X → ℝ) (f : X → Y) (hp : ∀ x, 0 ≤ p x) (y : Y) :
    0 ≤ mass p f y :=
  sum_nonneg (fun x _ => by split <;> first | exact hp x | exact le_rfl)

theorem transport (p : X → ℝ) (f : X → Y) (g : Y → ℝ) :
    ∑ y, mass p f y * g y = ∑ x, p x * g (f x) := by
  classical
  simp only [mass, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem total (p : X → ℝ) (f : X → Y) (hp : ∑ x, p x = 1) :
    ∑ y, mass p f y = 1 := by
  simpa using (transport p f (fun _ => 1)).trans (by simpa using hp)

theorem event (p : X → ℝ) (f : X → Y) (P : Y → Prop) :
    ∑ y ∈ univ.filter P, mass p f y = ∑ x ∈ univ.filter (fun x => P (f x)), p x := by
  classical
  simpa only [sum_filter, mul_ite, mul_one, mul_zero] using
    transport p f (fun y => if P y then 1 else 0)

#print axioms event
end Paper01.Upper.FiniteImageLaw
