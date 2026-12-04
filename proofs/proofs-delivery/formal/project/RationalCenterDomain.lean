import RationalLP
import RestrictedSolve
import DenseCenters
import SparseFeasible

/-! The finite rational inequalities for the column domains in §§3 and 6.
Both signs of the total-mass constraint are present. Absent physical rows
contribute only zero inequalities, so arbitrary row sets can be used without
adding a decidability hypothesis to the public theorem. -/
namespace Paper01.RationalCenters
open Finset RationalLP Upper
open scoped Classical

abbrev DomainRow (I J : Type*) := J ⊕ (Bool ⊕ I)

variable {I J : Type*}

noncomputable def domainCoeff (A : I → J → ℚ) (B : Set I) : DomainRow I J → J → ℚ
  | .inl c, j => if j=c then -1 else 0
  | .inr (.inl false), _ => 1
  | .inr (.inl true), _ => -1
  | .inr (.inr i), j => if i ∈ B then A i j else 0

noncomputable def domainRhs (B : Set I) (v : ℚ) : DomainRow I J → ℚ
  | .inl _ => 0
  | .inr (.inl false) => 1
  | .inr (.inl true) => -1
  | .inr (.inr i) => if i ∈ B then v else 0

variable [Fintype J]

theorem nonneg_slack (A : I → J → ℚ) (B : Set I) (v : ℚ) (x : J → ℝ) (j : J) :
    slack (domainCoeff A B) (domainRhs B v) x (.inl j) = x j := by
  classical
  have single : (∑ c, (domainCoeff A B (.inl j) c:ℝ)*x c) = -x j := by
    rw [Finset.sum_eq_single j]
    · simp [domainCoeff]
    · intro k _ hk
      simp [domainCoeff, hk]
    · simp
  simp [slack, domainRhs, single]

theorem mass_upper_slack (A : I → J → ℚ) (B : Set I) (v : ℚ) (x : J → ℝ) :
    slack (domainCoeff A B) (domainRhs B v) x (.inr (.inl false)) = 1 - ∑ j, x j := by
  simp [slack, domainCoeff, domainRhs]

theorem mass_lower_slack (A : I → J → ℚ) (B : Set I) (v : ℚ) (x : J → ℝ) :
    slack (domainCoeff A B) (domainRhs B v) x (.inr (.inl true)) = (∑ j, x j) - 1 := by
  simp [slack, domainCoeff, domainRhs, sum_neg_distrib]
  ring

theorem physical_slack (A : I → J → ℚ) (B : Set I) (v : ℚ) (x : J → ℝ) (i : I) :
    slack (domainCoeff A B) (domainRhs B v) x (.inr (.inr i)) =
      if i ∈ B then (v:ℝ) - DenseTransfer.dot x (fun j => (A i j:ℝ)) else 0 := by
  classical
  by_cases h : i ∈ B <;> simp [slack, domainCoeff, domainRhs, h, DenseTransfer.dot, mul_comm]

theorem domain_iff (A : I → J → ℚ) (B : Set I) (v : ℚ) (x : J → ℝ) :
    (∀ r, 0 ≤ slack (domainCoeff A B) (domainRhs (J := J) B v) x r) ↔
      x ∈ RestrictedSolve.feasible (fun i j => (A i j:ℝ)) B (v:ℝ) := by
  classical
  constructor
  · intro h
    have low := h (.inr (.inl true))
    have up := h (.inr (.inl false))
    rw [mass_lower_slack] at low
    rw [mass_upper_slack] at up
    refine ⟨⟨fun j => (nonneg_slack A B v x j) ▸ h (.inl j), by linarith⟩, ?_⟩
    intro i hi
    have hrow := h (.inr (.inr i))
    rw [physical_slack, if_pos hi] at hrow
    exact sub_nonneg.mp hrow
  · intro h r
    rcases r with j | (b | i)
    · rw [nonneg_slack]
      exact h.1.1 j
    · cases b
      · simp [mass_upper_slack, h.1.2]
      · simp [mass_lower_slack, h.1.2]
    · rw [physical_slack]
      split
      · exact sub_nonneg.mpr (h.2 i ‹i ∈ B›)
      · rfl

theorem sparse_domain (A : I → J → ℝ) (B : Set I) (v : ℝ) :
    SparseMass.feasible A v B = RestrictedSolve.feasible A B v := by
  ext x
  simp only [SparseMass.feasible, RestrictedSolve.feasible, SparseMass.rowPayoff, DenseTransfer.dot]
  simp only [mul_comm]

theorem dense_domain (A : I → J → ℝ) (B : Finset I) (v : ℝ) :
    DensePotential.feasible A B v = RestrictedSolve.feasible A (B : Set I) v := by
  ext x
  simp only [DensePotential.feasible, RestrictedSolve.feasible, DenseTransfer.dot, mem_coe]
  simp only [mul_comm]

/-- Instantiate the same inequalities with the mandatory virtual row of
§6 and an arbitrary selected set of genuine rows. -/
theorem virtual_domain_iff (A : I → J → ℚ) (V : J → ℚ) (B : Set I) (v : ℚ)
    (x : J → ℝ) :
    let M : Option I → J → ℚ := fun h => h.elim V A
    let S : Set (Option I) := fun h => h.elim True (fun i => i ∈ B)
    (∀ r, 0 ≤ slack (domainCoeff M S) (domainRhs (J := J) S v) x r) ↔
      x ∈ SparseMass.feasible (fun h j => (M h j:ℝ)) (v:ℝ) S := by
  intro M S
  have eq := sparse_domain (fun h j => (M h j:ℝ)) S (v:ℝ)
  exact (domain_iff M S v x).trans (iff_of_eq (congrArg (fun K => x ∈ K) eq.symm))

theorem feasible_rational_point [Fintype I] (A : I → J → ℚ) (B : Set I) (v : ℚ)
    (ne : (RestrictedSolve.feasible (fun i j => (A i j:ℝ)) B (v:ℝ)).Nonempty) :
    ∃ x : J → ℚ, (fun j => (x j:ℝ)) ∈ RestrictedSolve.feasible (fun i j => (A i j:ℝ)) B (v:ℝ) := by
  obtain ⟨p, hp⟩ := ne
  obtain ⟨q, hq⟩ := rational_same_face (domainCoeff A B) (domainRhs B v) p
    ((domain_iff A B v p).2 hp)
  exact ⟨q, (domain_iff A B v _).1 (fun r => (hq r).1)⟩

#print axioms domain_iff
#print axioms feasible_rational_point
end Paper01.RationalCenters
