import M5Dyadic

namespace Review
open Finset Real Paper01 ColumnSampling SamplingHit Upper DensePotential
open scoped Classical
noncomputable section
variable {n T : ℕ} [NeZero n]

/-- The explicit positive number of samples succeeds simultaneously for
all admissible vectors, with the product law written out. -/
theorem lemma22_sampling (A : Fin n → Fin n → ℝ) (hA : ∀ i j, A i j ∈ Set.Icc 0 1)
    (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1)
    {D δ ξ : ℝ} (hD : 1≤D) (hd : 0<δ) (hd1 : δ<1) (hf : 0<ξ) (hf1 : ξ<1) :
    ∃ N : ℕ, 0<N ∧ (N:ℝ) ≤ 2100*(D/δ)*((δ⁻¹)^2*(log (2*(n:ℝ)))^2 + log (2/(δ*ξ))) ∧
      1-ξ ≤ ∑ w : Fin N → Fin n, if Covers A p D δ w then ∏ i, p (w i) else 0 := by
  let N := sampleSize n n D δ ξ
  refine ⟨N,by unfold N sampleSize;omega,
    Full.ManuscriptSampleSizes.columns NeZero.one_le hD hd hd1.le hf hf1.le,?_⟩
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

/-- The centers are selected once. The resulting bound applies at every
positive clipping exponent and therefore at both scales used in the paper. -/
theorem lemma23_centers (K : ℕ → Set (Fin n → ℝ))
    (nested : ∀ t<T, K (t+1) ⊆ K t)
    (nonempty : ∀ t≤T, (K t).Nonempty)
    (compact : ∀ t≤T, IsCompact (K t))
    (convex : ∀ t≤T, Convex ℝ (K t))
    (prob : ∀ t≤T, ∀ v ∈ K t, (∀ j, 0≤v j) ∧ ∑ j, v j = 1) :
    let L := potentialDepth n
    ∃ p : ℕ → Fin n → ℝ, (∀ t≤T, p t ∈ K t ∧ IsMinOn (potential L) (K t) (p t)) ∧
      ∀ θ : ℝ, 0<θ →
      let D := (2:ℝ) ^ clippingExponent n θ
      let r := fun t j => (p t j + 1/(n:ℝ))/2
      (∑ t ∈ range T, ∑ j, max (p (t+1) j - D*r t j) 0) ≤
        2*((L:ℝ)+1)/(logb 2 D-4) ∧ 2*((L:ℝ)+1)/(logb 2 D-4) ≤ 8/θ := by
  let L := potentialDepth n
  have cont : Continuous (potential (ι:=Fin n) L) := by
    unfold potential
    fun_prop
  have ex (t : ℕ) : ∃ v, t≤T → v ∈ K t ∧ IsMinOn (potential L) (K t) v := by
    by_cases h : t≤T
    · obtain ⟨x,hx,hx'⟩ := (compact t h).exists_isMinOn (nonempty t h) cont.continuousOn
      exact ⟨x,fun _ => ⟨hx,hx'⟩⟩
    exact ⟨0,fun u => (h u).elim⟩
  choose p hp using ex
  refine ⟨p,hp,?_⟩
  intro θ hθ
  have e := PaperChecks.lemma23 hθ K nested (fun t ht => convex t ht.le) prob p
    (fun t ht => (hp t ht).1) (fun t ht _ hq => (hp t ht.le).2 hq)
  dsimp only
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2),mul_one]
  exact e

#print axioms lemma22_sampling
#print axioms lemma23_centers
end
end Review

