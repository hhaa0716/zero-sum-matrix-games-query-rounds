import RationalCenterDomain
import RationalFaceTest
import RationalTestGame

/-! Exact rational primal and dual solutions for the restricted saddle
in §3. The comparisons in the certificate range over real mixed
strategies, including all real columns that satisfy the observed rows. -/
namespace Paper01.RationalRestricted
open Finset Upper
open scoped Classical

variable {H I J : Type} [Fintype H] [Fintype I] [Fintype J] [Nonempty I]

/-- A finite rational game over a nonempty compact rational polyhedron
has a common rational value, rational optimal row mixing weights, and a
rational optimal point of the column domain. -/
theorem on_polyhedron (M : I → J → ℚ) (C : H → J → ℚ) (b : H → ℚ)
    (Y : Set (J → ℝ))
    (domain : ∀ z : J → ℝ, z ∈ Y ↔ ∀ h, 0 ≤ RationalLP.slack C b z h)
    (conv : Convex ℝ Y) (compact : IsCompact Y) (ne : Y.Nonempty) :
    ∃ (x : I → ℚ) (y : J → ℚ) (w : ℚ),
      RestrictedSolve.Valid (fun i j => (M i j : ℝ)) Y
        ⟨fun j => (y j:ℝ), fun i => (x i:ℝ), (w:ℝ)⟩ := by
  classical
  obtain ⟨F,nonempty,feasible,test⟩ := RationalFaceTest.finite_tests C b Y domain compact ne
  obtain ⟨q,hq⟩ := nonempty
  let : Nonempty {p // p ∈ F} := ⟨⟨q,hq⟩⟩
  apply RationalTestGame.solve M Y conv (fun k : {p // p ∈ F} => k.val)
    (fun k => feasible k.val k.property)
  intro f z hz
  obtain ⟨p,hp,optimal⟩ := test f z hz
  exact ⟨⟨p,hp⟩,optimal⟩

/-- The restricted domain used by the paper is the simplex cut by one
linear inequality for each observed row. Its witness can have arbitrary
real coordinates. The resulting saddle strategies and value are rational. -/
theorem on_observed_rows (M : I → J → ℚ) (A : H → J → ℚ) (B : Set H) (c : ℚ)
    (ne : (RestrictedSolve.feasible (fun i j => (A i j:ℝ)) B (c:ℝ)).Nonempty) :
    ∃ (x : I → ℚ) (y : J → ℚ) (w : ℚ),
      RestrictedSolve.Valid (fun i j => (M i j : ℝ))
        (RestrictedSolve.feasible (fun i j => (A i j:ℝ)) B (c:ℝ))
        ⟨fun j => (y j:ℝ), fun i => (x i:ℝ), (w:ℝ)⟩ := by
  classical
  exact on_polyhedron M (RationalCenters.domainCoeff A B) (RationalCenters.domainRhs B c) _
    (fun z => (RationalCenters.domain_iff A B c z).symm)
    (RestrictedSolve.feasible_convex _ _ _) (RestrictedSolve.feasible_compact _ _ _) ne

omit [Fintype H] in
/-- Specialization to the *actual* matrix used in the local algorithm:
use entries of the observed rows and sampled columns, and fill the rest
with one. Feasibility at v supplies feasibility at v + δ. -/
theorem local_solve (A : I → J → ℚ) (B : Set I) (sample : Set J) (v δ : ℚ) (hδ : 0 ≤ δ)
    (ne : (RestrictedSolve.feasible (fun i j => (A i j:ℝ)) B (v:ℝ)).Nonempty) :
    ∃ (x : I → ℚ) (y : J → ℚ) (w : ℚ),
      RestrictedSolve.Valid (DenseTransfer.filled (fun i j => (A i j:ℝ)) B sample)
        (RestrictedSolve.feasible (fun i j => (A i j:ℝ)) B ((v:ℝ)+(δ:ℝ)))
        ⟨fun j => (y j:ℝ), fun i => (x i:ℝ), (w:ℝ)⟩ := by
  classical
  let M (i : I) (j : J) : ℚ := if i ∈ B ∨ j ∈ sample then A i j else 1
  have castM : (fun i j => (M i j:ℝ)) = DenseTransfer.filled (fun i j => (A i j:ℝ)) B sample := by
    funext i j
    by_cases h : i ∈ B ∨ j ∈ sample <;> simp [M,DenseTransfer.filled,h]
  have enlarged : (RestrictedSolve.feasible (fun i j => (A i j:ℝ)) B ((v+δ:ℚ):ℝ)).Nonempty := by
    obtain ⟨p,hp⟩ := ne
    refine ⟨p,hp.1,fun i hi => (hp.2 i hi).trans ?_⟩
    exact_mod_cast (le_add_of_nonneg_right hδ : v ≤ v+δ)
  have cert := on_observed_rows M A B (v+δ) enlarged
  simpa only [castM, Rat.cast_add] using cert

#print axioms on_polyhedron
#print axioms local_solve
end Paper01.RationalRestricted
