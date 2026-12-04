import RationalLP
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Tactic

/-! The rational epigraph LP of a finite sum of coordinate hinges.
Original variables are indexed by J and one auxiliary variable by each
hinge in K. All constraint coefficients and objective coefficients are
rational, even though the comparison is against all real feasible points. -/
namespace Paper01.HingeRational
open Finset Paper01.RationalLP
noncomputable section
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

def value (pick : K → J) (θ : K → ℚ) (x : J → ℝ) : ℝ :=
  ∑ k, max (x (pick k) - (θ k:ℝ)) 0

omit [Fintype J] in
theorem value_cast (pick : K → J) (θ : K → ℚ) (x : J → ℚ) :
    value pick θ (fun j => (x j:ℝ)) = ((∑ k, max (x (pick k)-θ k) 0 : ℚ):ℝ) := by
  simp [value]

abbrev Variables (J K : Type*) := J ⊕ K
abbrev Constraints (I K : Type*) := I ⊕ (K ⊕ K)

section
variable [DecidableEq J] [DecidableEq K]

/-- Besides old constraints, enforce -u_k ≤ 0 and x_(pick k) - u_k ≤ θ_k. -/
def coeff (A : I → J → ℚ) (pick : K → J) : Constraints I K → Variables J K → ℚ
  | .inl i => Sum.elim (A i) (fun _ => 0)
  | .inr (.inl k) => Sum.elim (fun _ => 0) (Pi.single k (-1))
  | .inr (.inr k) => Sum.elim (Pi.single (pick k) 1) (Pi.single k (-1))

def rhs (b : I → ℚ) (θ : K → ℚ) : Constraints I K → ℚ
  | .inl i => b i
  | .inr (.inl _) => 0
  | .inr (.inr k) => θ k

def obj : Variables J K → ℚ := Sum.elim (fun _ => 0) (fun _ => 1)

private theorem single_dot {S : Type*} [Fintype S] [DecidableEq S] (i : S) (a : ℚ)
    (z : S → ℝ) :
    ∑ j, (((Pi.single i a : S → ℚ) j):ℝ)*z j = (a:ℝ)*z i := by
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

omit [Fintype I] in
theorem constraints_iff (A : I → J → ℚ) (b : I → ℚ) (pick : K → J) (θ : K → ℚ)
    (z : Variables J K → ℝ) :
    (∀ i, 0 ≤ slack (coeff A pick) (rhs b θ) z i) ↔
    (∀ i, 0 ≤ slack A b (fun j => z (.inl j)) i) ∧
    ∀ k, max (z (.inl (pick k)) - (θ k:ℝ)) 0 ≤ z (.inr k) := by
  have old (i : I) : slack (coeff A pick) (rhs b θ) z (.inl i) =
      slack A b (fun j => z (.inl j)) i := by
    simp [slack,coeff,rhs,Fintype.sum_sum_type]
  have pos (k : K) : slack (coeff A pick) (rhs b θ) z (.inr (.inl k)) = z (.inr k) := by
    simp [slack,coeff,rhs,Fintype.sum_sum_type,single_dot]
  have major (k : K) : slack (coeff A pick) (rhs b θ) z (.inr (.inr k)) =
      (θ k:ℝ)-z (.inl (pick k)) + z (.inr k) := by
    simp [slack,coeff,rhs,Fintype.sum_sum_type,single_dot]
    ring
  constructor
  · intro h
    refine ⟨fun i => old i ▸ h (.inl i), fun k => max_le ?_ (pos k ▸ h (.inr (.inl k)))⟩
    have hh := h (.inr (.inr k))
    rw [major] at hh
    linarith
  · rintro ⟨ho,hh⟩ (i | (k | k))
    · rw [old]; exact ho i
    · rw [pos]; exact (max_le_iff.mp (hh k)).2
    · rw [major]; linarith [(max_le_iff.mp (hh k)).1]

omit [DecidableEq J] [DecidableEq K] in
theorem linear_value (z : Variables J K → ℝ) :
    ∑ j, ((obj j:ℚ):ℝ)*z j = ∑ k, z (.inr k) := by
  simp [obj,Fintype.sum_sum_type]

/-- Any attained minimum of the finite hinge objective on the rational
feasible set has a rational optimizer attaining precisely the same value. -/
theorem rational_hinge_min (A : I → J → ℚ) (b : I → ℚ) (pick : K → J) (θ : K → ℚ)
    (x : J → ℝ) (hx : ∀ i, 0 ≤ slack A b x i)
    (opt : ∀ p : J → ℝ, (∀ i, 0 ≤ slack A b p i) → value pick θ x ≤ value pick θ p) :
    ∃ q : J → ℚ, (∀ i, 0 ≤ slack A b (fun j => (q j:ℝ)) i) ∧
      value pick θ (fun j => (q j:ℝ)) = value pick θ x := by
  let lift : Variables J K → ℝ :=
    Sum.elim x (fun k => max (x (pick k)-(θ k:ℝ)) 0)
  have hLift := (constraints_iff A b pick θ lift).2 ⟨hx,fun _ => le_rfl⟩
  have hOpt (z : Variables J K → ℝ) (hz : ∀ i, 0 ≤ slack (coeff A pick) (rhs b θ) z i) :
      (∑ j, ((obj j:ℚ):ℝ)*lift j) ≤ ∑ j, ((obj j:ℚ):ℝ)*z j := by
    rw [linear_value,linear_value]
    obtain ⟨ho,hh⟩ := (constraints_iff A b pick θ z).1 hz
    exact (opt _ ho).trans (sum_le_sum (fun k _ => hh k))
  obtain ⟨z,hz,eq⟩ := rational_minimizer (coeff A pick) (rhs b θ) lift
    (fun j => ((obj j:ℚ):ℝ)) hLift hOpt
  obtain ⟨ho,hh⟩ := (constraints_iff A b pick θ (fun j => (z j:ℝ))).1 hz
  refine ⟨fun j => z (.inl j),ho,le_antisymm ?_ (opt _ ho)⟩
  rw [linear_value,linear_value] at eq
  exact (sum_le_sum (fun k _ => hh k)).trans_eq eq

#print axioms rational_hinge_min
end
end
end Paper01.HingeRational
