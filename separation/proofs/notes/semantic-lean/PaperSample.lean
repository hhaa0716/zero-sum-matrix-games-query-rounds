import Q5Dyadic

namespace Review
open Finset Real Paper01 ColumnSampling SamplingHit Upper DensePotential
open scoped Classical
noncomputable section
variable {n T : ℕ} [NeZero n]

/-- Paper Lemma 22 with the sample size fixed before the unknown board or
the sampling law. For each board and law the event covers all dominated
subprobabilities at once. The value of N is explicit in the conclusion. -/
theorem lemma22_uniform (n : ℕ) [NeZero n] {D δ ξ : ℝ}
    (hD : 1 ≤ D) (hd : 0 < δ) (hd1 : δ < 1) (hf : 0 < ξ) (hf1 : ξ < 1) :
    ∃ N : ℕ, N = sampleSize n n D δ ξ ∧ 0 < N ∧
      (N : ℝ) ≤ 2100 * (D/δ) * ((δ⁻¹)^2 * (log (2*(n:ℝ)))^2 + log (2/(δ*ξ))) ∧
      ∀ A : Fin n → Fin n → ℝ, (∀ i j, A i j ∈ Set.Icc 0 1) →
      ∀ p : Fin n → ℝ, (∀ j, 0 ≤ p j) → (∑ j, p j) = 1 →
      1-ξ ≤ ∑ w : Fin N → Fin n, if Covers A p D δ w then ∏ i, p (w i) else 0 := by
  let N := sampleSize n n D δ ξ
  refine ⟨N, rfl, by unfold N sampleSize; omega,
    Full.ManuscriptSampleSizes.columns NeZero.one_le hD hd hd1.le hf hf1.le, ?_⟩
  intro A hA p hp ht
  have e := column_sampling_explicit A hA p hp ht D δ ξ
    (lt_of_lt_of_le zero_lt_one hD) hd hf
  let f (m : ℕ) := failureMass m p (Covers A p D δ)
  change f (sampleSize (Fintype.card (Fin n)) (Fintype.card (Fin n)) D δ ξ) ≤ ξ at e
  rw [Fintype.card_fin] at e
  change failureMass N p (Covers A p D δ) ≤ ξ at e
  have h := sum_filter_add_sum_filter_not (univ : Finset (Fin N → Fin n))
    (Covers A p D δ) (drawWeight p)
  rw [drawWeight_total p ht N] at h
  rw [← sum_filter]
  change 1-ξ ≤ ∑ w ∈ univ.filter (Covers A p D δ), drawWeight p w
  unfold failureMass at e
  linarith

/-- The centers may be any minimizing sequence, selected before the
clipping scale. The existence assertion is Review.lemma23_centers. -/
theorem lemma23_any_centers (K : ℕ → Set (Fin n → ℝ))
    (nested : ∀ t<T, K (t+1) ⊆ K t)
    (convex : ∀ t≤T, Convex ℝ (K t))
    (prob : ∀ t≤T, ∀ v ∈ K t, (∀ j, 0≤v j) ∧ ∑ j, v j = 1)
    (p : ℕ → Fin n → ℝ)
    (center : ∀ t≤T, p t ∈ K t ∧ IsMinOn (potential (potentialDepth n)) (K t) (p t)) :
    let L := potentialDepth n
    ∀ θ : ℝ, 0 < θ →
      let D := (2:ℝ) ^ clippingExponent n θ
      let r := fun t j => (p t j + 1/(n:ℝ))/2
      (∑ t ∈ range T, ∑ j, max (p (t+1) j - D*r t j) 0) ≤
        2*((L:ℝ)+1)/(logb 2 D-4) ∧ 2*((L:ℝ)+1)/(logb 2 D-4) ≤ 8/θ := by
  intro L θ hθ
  have e := PaperChecks.lemma23 hθ K nested (fun t ht => convex t ht.le) prob p
    (fun t ht => (center t ht).1) (fun t ht _ hq => (center t ht.le).2 hq)
  dsimp only
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2), mul_one]
  exact e

#check lemma22_uniform
#print axioms lemma22_uniform
#check lemma23_any_centers
#print axioms lemma23_any_centers
end
end Review
