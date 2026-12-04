import ZeroError
import Mathlib.Tactic

/-! Sparse-side promises use a list of public length and arbitrary hidden
labels and weights. Labels may repeat, so all smaller supports are included. -/
namespace Paper01.GapRationalSparseGeometry
open Upper.IntervalSolver Finset
open scoped Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

theorem saddle (A : I → J → ℝ) :
    ∃ x : Mix I, ∃ y : Mix J, lower A x (gameValue A) ∧ upper A y (gameValue A) := by
  obtain ⟨x,y,h⟩ := Upper.ZeroError.exact_pair A
  have cert := Upper.ZeroError.certificate_sound A x y
  change lower A x (Upper.ZeroError.lo A x) ∧ upper A y (Upper.ZeroError.hi A y) at cert
  change Upper.ZeroError.hi A y - Upper.ZeroError.lo A x ≤ 0 at h
  obtain ⟨lo,hi⟩ := bounds_value cert.1 cert.2
  refine ⟨x,y,?_,?_⟩
  · intro j
    linarith [cert.1 j]
  · intro i
    linarith [cert.2 i]

theorem mean_complement {K : Type*} [Fintype K] (x : Mix K) (f : K → ℝ) :
    mean x (fun k => 1-f k) = 1-mean x f := by
  unfold mean
  simp_rw [mul_sub,mul_one,sum_sub_distrib,x.property.2]

def SparseSide (A : I → J → ℝ) (w : ℕ) (η : ℝ) : Prop :=
  (∃ (lab : Fin w → I) (x : Mix (Fin w)), ∀ j,
    gameValue A - η ≤ mean x (fun k => A (lab k) j)) ∨
  (∃ (lab : Fin w → J) (y : Mix (Fin w)), ∀ i,
    mean y (fun k => A i (lab k)) ≤ gameValue A + η)

theorem row_bracket {A : I → J → ℝ} {w : ℕ} [NeZero w] {η : ℝ}
    (lab : Fin w → I) (x : Mix (Fin w))
    (good : ∀ j, gameValue A - η ≤ mean x (fun k => A (lab k) j)) :
    let r := gameValue (fun k j => A (lab k) j)
    gameValue A - η ≤ r ∧ r ≤ gameValue A := by
  obtain ⟨_,y,_,hi⟩ := saddle A
  exact bounds_value (A := fun k j => A (lab k) j) (x := x) (y := y) good
    (fun k => hi (lab k))

theorem column_bracket {A : I → J → ℝ} {w : ℕ} [NeZero w] {η : ℝ}
    (lab : Fin w → J) (y : Mix (Fin w))
    (good : ∀ i, mean y (fun k => A i (lab k)) ≤ gameValue A + η) :
    let r := gameValue (fun k i => 1-A i (lab k))
    1 - gameValue A - η ≤ r ∧ r ≤ 1 - gameValue A := by
  obtain ⟨x,_,lo,_⟩ := saddle A
  apply bounds_value (A := fun k i => 1-A i (lab k)) (x := y) (y := x)
  · intro i
    rw [mean_complement]
    linarith [good i]
  · intro k
    rw [mean_complement]
    linarith [lo (lab k)]

#print axioms row_bracket
#print axioms column_bracket
end
end Paper01.GapRationalSparseGeometry
