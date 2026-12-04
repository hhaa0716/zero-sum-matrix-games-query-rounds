import HingeRational
import RationalCenterDomain
import CenterObjectives

/-! The two specific LP centers in §§3 and 6. Both minimize their paper
objective against all real feasible distributions. Rationality applies to
rational matrix and threshold data; the dyadic knots of §3 are rational
for every integer depth. -/
namespace Paper01.RationalCenters
open Finset Paper01.Upper
noncomputable section
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

/-- No minimizer is assumed: compactness supplies an attained minimum,
and the rational auxiliary-variable LP supplies a rational optimizer. -/
theorem center_on_observed_rows (A : I → J → ℚ) (B : Set I) (v : ℚ) (pick : K → J) (θ : K → ℚ)
    (hne : (RestrictedSolve.feasible (fun i j => (A i j:ℝ)) B (v:ℝ)).Nonempty) :
    ∃ q : J → ℚ, (fun j => (q j:ℝ)) ∈ RestrictedSolve.feasible (fun i j => (A i j:ℝ)) B (v:ℝ) ∧
      ∀ z ∈ RestrictedSolve.feasible (fun i j => (A i j:ℝ)) B (v:ℝ),
        HingeRational.value pick θ (fun j => (q j:ℝ)) ≤ HingeRational.value pick θ z := by
  classical
  have cont : Continuous (HingeRational.value pick θ) := by
    unfold HingeRational.value
    fun_prop
  obtain ⟨x,hx,hmin⟩ := (RestrictedSolve.feasible_compact (fun i j => (A i j:ℝ)) B v).exists_isMinOn
    hne cont.continuousOn
  obtain ⟨q,hq,eq⟩ := HingeRational.rational_hinge_min (domainCoeff A B) (domainRhs (J:=J) B v)
    pick θ x ((domain_iff A B v x).2 hx) (fun z hz => hmin ((domain_iff A B v z).1 hz))
  exact ⟨q,(domain_iff A B v _).1 hq,fun z hz => eq.trans_le (hmin hz)⟩

/-- At rational input, §3's exact dyadic center can be chosen rational at every LP call. -/
theorem dense_center (A : I → J → ℚ) (B : Set I) (v : ℚ) (L : ℕ)
    (hne : (RestrictedSolve.feasible (fun i j => (A i j:ℝ)) B (v:ℝ)).Nonempty) :
    ∃ q : J → ℚ, (fun j => (q j:ℝ)) ∈ RestrictedSolve.feasible (fun i j => (A i j:ℝ)) B (v:ℝ) ∧
      ∀ z ∈ RestrictedSolve.feasible (fun i j => (A i j:ℝ)) B (v:ℝ),
        Paper01.DensePotential.potential L (fun j => (q j:ℝ)) ≤ Paper01.DensePotential.potential L z := by
  obtain ⟨q,hq,ho⟩ := center_on_observed_rows A B v (densePick L) (denseThreshold L) hne
  refine ⟨q,hq,fun z hz => ?_⟩
  simpa only [dense_objective,HingeRational.value] using ho z hz

/-- In §§6–7 the matrix row index can include a virtual row: with a rational
virtual row and rational τ, the sparse threshold center can also be rational. -/
theorem sparse_center [DecidableEq J] (A : I → J → ℚ) (B : Set I) (v τ : ℚ) (F : Finset J)
    (hne : (RestrictedSolve.feasible (fun i j => (A i j:ℝ)) B (v:ℝ)).Nonempty) :
    ∃ q : J → ℚ, (fun j => (q j:ℝ)) ∈ RestrictedSolve.feasible (fun i j => (A i j:ℝ)) B (v:ℝ) ∧
      ∀ z ∈ RestrictedSolve.feasible (fun i j => (A i j:ℝ)) B (v:ℝ),
        Paper01.SparseMass.objective F (τ:ℝ) (fun j => (q j:ℝ)) ≤ Paper01.SparseMass.objective F (τ:ℝ) z := by
  obtain ⟨q,hq,ho⟩ := center_on_observed_rows A B v (sparsePick F) (sparseThreshold F τ) hne
  refine ⟨q,hq,fun z hz => ?_⟩
  simpa only [sparse_objective,HingeRational.value] using ho z hz

#print axioms dense_center
#print axioms sparse_center

/-- §6 in the original augmented row domain. F is the remaining set of
column labels. The none row denotes the virtual row and is always included.
The resulting rational center obeys the charge inequality used by §7. -/
theorem sparse_virtual_center [DecidableEq J] (A : I → J → ℚ) (V : J → ℚ)
    (B : Set I) (v τ : ℚ) (F : Finset J) :
    let M : Option I → J → ℚ := fun i => i.elim V A
    let S : Set (Option I) := fun i => i.elim True (fun r => r ∈ B)
    let Ar := fun i j => (M i j:ℝ)
    let Q := SparseMass.feasible Ar (v:ℝ) S
    Q.Nonempty → ∃ q : J → ℚ, (fun j => (q j:ℝ)) ∈ Q ∧
      (∀ z ∈ Q, SparseMass.objective F (τ:ℝ) (fun j => (q j:ℝ)) ≤ SparseMass.objective F (τ:ℝ) z) ∧
      ∀ z ∈ Q, SparseMass.charge F (τ:ℝ) (fun j => (q j:ℝ)) ≤
        ∑ j ∈ SparseMass.removed F (τ:ℝ) (fun j => (q j:ℝ)), z j := by
  intro M S Ar Q ne
  have eq : Q = RestrictedSolve.feasible Ar S (v:ℝ) := sparse_domain Ar S (v:ℝ)
  have ne' : (RestrictedSolve.feasible Ar S (v:ℝ)).Nonempty := eq ▸ ne
  obtain ⟨q,hq,ho⟩ := sparse_center M S v τ F ne'
  change (fun j => (q j:ℝ)) ∈ RestrictedSolve.feasible Ar S (v:ℝ) at hq
  change ∀ z ∈ RestrictedSolve.feasible Ar S (v:ℝ), _ at ho
  rw [← eq] at hq ho
  refine ⟨q,hq,ho,?_⟩
  intro z hz
  exact SparseMass.charge_le_removed (SparseMass.feasible_convex Ar (v:ℝ) S) hq hz
    (fun j _ => mem_Icc_of_mem_stdSimplex hq.1 j)
    (fun j _ => mem_Icc_of_mem_stdSimplex hz.1 j) ho

#print axioms sparse_virtual_center

/-- A common tie-breaking selector uses only the observed feasible set and
the specified objective. Equal inputs to the selector yield the same
rational vector before any further queries are issued. -/
noncomputable def selectQ (S : Set (J → ℝ)) (F : (J → ℝ) → ℝ) : J → ℚ :=
  open Classical in
  if h : ∃ q : J → ℚ, (fun j => (q j:ℝ)) ∈ S ∧
    ∀ z ∈ S, F (fun j => (q j:ℝ)) ≤ F z then h.choose else fun _ => 0

omit [Fintype J] in
theorem selectQ_spec (S : Set (J → ℝ)) (F : (J → ℝ) → ℝ)
    (h : ∃ q : J → ℚ, (fun j => (q j:ℝ)) ∈ S ∧
      ∀ z ∈ S, F (fun j => (q j:ℝ)) ≤ F z) :
    (fun j => (selectQ S F j:ℝ)) ∈ S ∧
      ∀ z ∈ S, F (fun j => (selectQ S F j:ℝ)) ≤ F z := by
  simpa only [selectQ,dif_pos h] using h.choose_spec
end
end Paper01.RationalCenters
