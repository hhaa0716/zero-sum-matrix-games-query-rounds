import GapEntropy
import GapEntropyTail

noncomputable section
open scoped BigOperators
namespace Paper01.GapEntropy
variable {ι : Type*} [Fintype ι]

/-- Existence plus the two amortization estimates for any sequence of nested
compact convex probability polytopes. The cutoff may differ at every step. -/
theorem path_bound (K : ℕ → Set (ι → ℝ))
    (hc : ∀ t, IsCompact (K t)) (hne : ∀ t, (K t).Nonempty)
    (hv : ∀ t, Convex ℝ (K t)) (hs : ∀ t, K (t+1) ⊆ K t)
    (hp : ∀ t z, z ∈ K t → ∀ i, 0 ≤ z i)
    (hm : ∀ t z, z ∈ K t → ∑ i, z i = 1) :
    ∃ p : ℕ → ι → ℝ, (∀ t, p t ∈ K t) ∧
      (∀ t z, z ∈ K t → entropy (p t) ≤ entropy z) ∧
      (∀ T, ∑ t ∈ Finset.range T, kl (p (t+1)) (p t) ≤ Real.log (Fintype.card ι : ℝ)) ∧
      ∀ (u : ℕ → ℝ) (_ : ∀ t, 1 ≤ u t) T,
        ∑ t ∈ Finset.range T, (u t-1) *
          ∑ i, max (p (t+1) i - Real.exp (u t) * p t i) 0 ≤ Real.log (Fintype.card ι : ℝ) := by
  choose p hmem hmin using fun t => center_exists (hc t) (hne t)
  have hkl (T : ℕ) : ∑ t ∈ Finset.range T, kl (p (t+1)) (p t) ≤
      Real.log (Fintype.card ι : ℝ) := by
    apply (nested_sum K p hv hp hmem hs hmin (fun t => hm t _ (hmem t)) T).trans
    have hlo := (GapEntropyTail.entropy_bounds (p 0) (hp 0 _ (hmem 0)) (hm 0 _ (hmem 0))).1
    have hhi := (GapEntropyTail.entropy_bounds (p T) (hp T _ (hmem T)) (hm T _ (hmem T))).2
    change _ ≤ entropy (p 0) at hlo
    change entropy (p T) ≤ _ at hhi
    linarith
  refine ⟨p, hmem, hmin, hkl, ?_⟩
  intro u hu T
  apply le_trans _ (hkl T)
  apply Finset.sum_le_sum
  intro t _
  have hsup (i : ι) : p t i = 0 → p (t+1) i = 0 :=
    center_support (hv t) (hp t) (hmem t) (hs t (hmem (t+1))) (hmin t)
  have htail := GapEntropyTail.total_tail_le (p (t+1)) (p t)
    (hp _ _ (hmem _)) (hp _ _ (hmem _)) hsup (hu t)
  rw [GapEntropyTail.sum_term_eq _ _ ((hm _ _ (hmem (t+1))).trans (hm _ _ (hmem t)).symm)] at htail
  exact htail

#print axioms path_bound
end Paper01.GapEntropy
