import RationalCenters

/-! Rational tie breaking for the §3 dyadic center. The charge is evaluated
on that actual selector at every stage; the selector is a function only of
the observed rows and threshold. -/
namespace Paper01.RationalDenseCharge

open Finset Paper01.RationalCenters Paper01.DensePotential Paper01.Upper
variable {I J : Type*} [Fintype J]

noncomputable def chooseCenter (A : I → J → ℚ) (B : Finset I) (v : ℚ) (L : ℕ) : J → ℚ :=
  selectQ (feasible (fun i j => (A i j:ℝ)) B (v:ℝ)) (potential L)

theorem chosen_spec [Fintype I] (A : I → J → ℚ) (B : Finset I) (v : ℚ) (L : ℕ)
    (ne : (feasible (fun i j => (A i j:ℝ)) B (v:ℝ)).Nonempty) :
    (fun j => (chooseCenter A B v L j:ℝ)) ∈ feasible (fun i j => (A i j:ℝ)) B (v:ℝ) ∧
    ∀ z ∈ feasible (fun i j => (A i j:ℝ)) B (v:ℝ),
      potential L (fun j => (chooseCenter A B v L j:ℝ)) ≤ potential L z := by
  let M (i : I) (j : J) : ℝ := A i j
  have eq := dense_domain M B (v:ℝ)
  change (feasible M B (v:ℝ)).Nonempty at ne
  obtain ⟨q,hq,ho⟩ := dense_center A (B:Set I) v L (eq ▸ ne)
  apply selectQ_spec
  refine ⟨q,eq.symm ▸ hq,fun z hz => ho z (eq ▸ hz)⟩

/-- Selector equality follows even when infinitely many dyadic minimizers
are available, as soon as the physical rows read by the trial agree. -/
theorem known_rows (A A' : I → J → ℚ) (B : Finset I) (v : ℚ) (L : ℕ)
    (agree : ∀ i ∈ B, ∀ j, A i j = A' i j) :
    chooseCenter A B v L = chooseCenter A' B v L := by
  have eq : feasible (fun i j => (A i j:ℝ)) B (v:ℝ) =
      feasible (fun i j => (A' i j:ℝ)) B (v:ℝ) := by
    ext z
    constructor
    · rintro ⟨hz, rows⟩
      exact ⟨hz,fun i hi => by simpa only [← agree i hi] using rows i hi⟩
    · rintro ⟨hz, rows⟩
      exact ⟨hz,fun i hi => by simpa only [agree i hi] using rows i hi⟩
  unfold chooseCenter
  rw [eq]

/-- The final nonempty domain certifies every earlier LP call because the
known physical rows grow. No rational or real center sequence is assumed. -/
theorem total_charge [Fintype I] {n T : ℕ} (hn : 1 ≤ n) (A : I → Fin n → ℚ)
    (B : ℕ → Finset I) (v : ℚ) (a : ℝ) (ha : 0 < a)
    (hnest : ∀ t < T, B t ⊆ B (t+1))
    (last : (feasible (fun i j => (A i j:ℝ)) (B T) (v:ℝ)).Nonempty) :
    let p : ℕ → Fin n → ℝ := fun t j => (chooseCenter A (B t) v (potentialDepth n) j:ℝ)
    ∑ t ∈ range T, clipped (clippingExponent n a) (1/(n:ℝ)) (p t) (p (t+1)) ≤ 8/a := by
  intro p
  apply actual_centers_charge hn (fun i j => (A i j:ℝ)) B (v:ℝ) a ha p hnest
  have incl : ∀ m ≤ T, ∀ t ≤ m, B t ⊆ B m := by
    intro m
    induction m with
    | zero =>
      intro _ t ht
      have ht' : t = 0 := by omega
      rw [ht']
    | succ m ih =>
      intro hm t ht
      by_cases he : t = m+1
      · rw [he]
      · exact (ih (by omega) t (by omega)).trans (hnest m (by omega))
  intro t ht
  apply chosen_spec
  obtain ⟨z, hz⟩ := last
  exact ⟨z, hz.1, fun i hi => hz.2 i (incl T le_rfl t ht hi)⟩

#print axioms known_rows
#print axioms total_charge
end Paper01.RationalDenseCharge
