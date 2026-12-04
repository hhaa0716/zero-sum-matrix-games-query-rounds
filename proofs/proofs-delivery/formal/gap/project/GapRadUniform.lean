import Mathlib.Tactic

/-! A finite random tape reduces a high-probability uniform estimate for
any nonempty test class, including uncountable classes, to the same
estimate for finite lists of tests. Only the list of tests is selected;
the resulting list is fixed before drawing the actual tape. -/
namespace Paper01.GapRad
open Finset
open scoped Classical

/-- The witness list uses at most one test per possible tape. This avoids
any topological or attainment assumption for a strict failure event. -/
theorem uniform_finite_witness {Ω Θ : Type*} [Fintype Ω] [Nonempty Θ]
    (p : Ω → ℝ) (bad : Θ → Ω → Prop) (δ : ℝ)
    (finite_bound : ∀ g : Ω → Θ,
      (∑ w ∈ univ.filter (fun w => ∃ k : Ω, bad (g k) w), p w) ≤ δ) :
    (∑ w ∈ univ.filter (fun w => ∃ θ, bad θ w), p w) ≤ δ := by
  classical
  let g (w : Ω) : Θ := if h : ∃ θ, bad θ w then h.choose else Classical.choice ‹Nonempty Θ›
  have same (w : Ω) : (∃ θ, bad θ w) ↔ ∃ k, bad (g k) w := by
    constructor
    · intro h
      refine ⟨w, ?_⟩
      simpa only [g, dif_pos h] using h.choose_spec
    · rintro ⟨k, hk⟩
      exact ⟨g k, hk⟩
  simpa only [←same] using finite_bound g

#print axioms uniform_finite_witness
end Paper01.GapRad
