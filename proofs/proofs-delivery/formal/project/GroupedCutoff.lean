import GroupMarks

/-! Only the groups of counts 0,…,H−1 are sampled. The recurrence can
therefore only be used on a prefix on which the algorithm has not
aborted. Induction extends the prefix by one round, then rules out an
abort at that round using the global denominator T. -/

namespace Paper01.Upper.GroupedCutoff

open Finset GroupMarks
open scoped Classical

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem empty_group {marks : ℕ → Finset I} {t h H : ℕ}
    (safe : ∀ i, tally marks t i < H) (hh : H ≤ h) : group marks t h = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  have e : tally marks t i = h := (mem_filter.mp hi).2
  have s := safe i
  omega

/-- Extend any bound on the fraction of a group satisfying P from
surveyed count classes to an arbitrary count class in a safe state. -/
theorem extend_coverage {marks : ℕ → Finset I} {t H h : ℕ} {η : ℝ}
    (P : I → Prop) [DecidablePred P] (safe : ∀ i, tally marks t i < H)
    (surveyed : h < H → (((group marks t h).filter P).card : ℝ) ≤ η * (group marks t h).card) :
    (((group marks t h).filter P).card : ℝ) ≤ η * (group marks t h).card := by
  by_cases hh : h < H
  · exact surveyed hh
  · simp [empty_group safe (by omega : H ≤ h)]

/-- If the sampling event delivers a fraction bound for just the H
surveyed groups whenever the current state is safe, then every prefix is
safe, including time T, and the recurrence holds for every count class. -/
theorem finite_prefix_until {n T u : ℕ} {a : ℝ} (hn : 1 < n) (hT : 0 < T)
    (hu : u ≤ T) (ha : 0 < a)
    (marks : ℕ → Finset (Fin n))
    (surveyed : ∀ t < u, (∀ i, tally marks t i < ⌈1/a⌉₊+1) →
      ∀ h < ⌈1/a⌉₊+1, ((group marks t h ∩ marks t).card : ℝ) ≤
        ((n:ℝ)^(-a)/(T:ℝ)) * (group marks t h).card) :
    (∀ t ≤ u, ∀ i, tally marks t i < ⌈1/a⌉₊+1) ∧
      GoodGroups marks u ((n:ℝ)^(-a)/(T:ℝ)) := by
  let H := ⌈1/a⌉₊+1
  let η := ((n:ℝ)^(-a)/(T:ℝ))
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have inv : ∀ t ≤ u, (∀ i, tally marks t i < H) ∧ GoodGroups marks t η := by
    intro t ht
    induction t with
    | zero =>
      exact ⟨fun i => by simp [tally,H], fun _ ht => by omega⟩
    | succ t ih =>
      obtain ⟨safe, prev⟩ := ih (by omega)
      have good : GoodGroups marks (t+1) η := by
        intro j hj h
        by_cases earlier : j < t
        · exact prev j earlier h
        · have e : j = t := by omega
          subst j
          by_cases sampled : h < H
          · exact surveyed t (by omega) safe h sampled
          · simp [empty_group safe (by omega : H ≤ h)]
      refine ⟨fun i => no_row_reaches hη good (le_refl _) H ?_ i, good⟩
      simpa only [Fintype.card_fin] using MarkCounts.binomial_lt_one hn hT (ht.trans hu)
        (MarkCounts.cutoff_exponent ha)
  exact ⟨fun t ht => (inv t ht).1,(inv u le_rfl).2⟩

theorem finite_prefix {n T : ℕ} {a : ℝ} (hn : 1 < n) (hT : 0 < T) (ha : 0 < a)
    (marks : ℕ → Finset (Fin n))
    (surveyed : ∀ t < T, (∀ i, tally marks t i < ⌈1/a⌉₊+1) →
      ∀ h < ⌈1/a⌉₊+1, ((group marks t h ∩ marks t).card : ℝ) ≤
        ((n:ℝ)^(-a)/(T:ℝ)) * (group marks t h).card) :
    (∀ t ≤ T, ∀ i, tally marks t i < ⌈1/a⌉₊+1) ∧
      GoodGroups marks T ((n:ℝ)^(-a)/(T:ℝ)) :=
  finite_prefix_until hn hT le_rfl ha marks surveyed

/-- The sampled group event controls true row payoffs; the algorithm
marks using empirical estimates. This version makes the threshold
transfer before extending the safe prefix. -/
theorem finite_prefix_from_estimates_until {n T u : ℕ} {a v δ : ℝ}
    (hn : 1 < n) (hT : 0 < T) (hu : u ≤ T) (ha : 0 < a) (marks : ℕ → Finset (Fin n))
    (pay estimate : ℕ → Fin n → ℝ)
    (coverage : ∀ t < u, (∀ i, tally marks t i < ⌈1/a⌉₊+1) →
      ∀ h < ⌈1/a⌉₊+1,
        (((group marks t h).filter (fun i => v+3*δ < pay t i)).card : ℝ) ≤
          ((n:ℝ)^(-a)/(T:ℝ)) * (group marks t h).card)
    (accuracy : ∀ t < u, ∀ i, estimate t i ≤ pay t i + δ)
    (threshold : ∀ t < u, ∀ i ∈ marks t, v+4*δ < estimate t i) :
    (∀ t ≤ u, ∀ i, tally marks t i < ⌈1/a⌉₊+1) ∧
      GoodGroups marks u ((n:ℝ)^(-a)/(T:ℝ)) := by
  apply finite_prefix_until hn hT hu ha marks
  intro t ht safe h hh
  apply le_trans _ (coverage t ht safe h hh)
  have sub : group marks t h ∩ marks t ⊆
      (group marks t h).filter (fun i => v+3*δ < pay t i) := by
    intro i hi
    obtain ⟨hg,hm⟩ := mem_inter.mp hi
    exact mem_filter.mpr ⟨hg,by linarith [threshold t ht i hm, accuracy t ht i]⟩
  exact_mod_cast card_le_card sub

theorem finite_prefix_from_estimates {n T : ℕ} {a v δ : ℝ}
    (hn : 1 < n) (hT : 0 < T) (ha : 0 < a) (marks : ℕ → Finset (Fin n))
    (pay estimate : ℕ → Fin n → ℝ)
    (coverage : ∀ t < T, (∀ i, tally marks t i < ⌈1/a⌉₊+1) →
      ∀ h < ⌈1/a⌉₊+1,
        (((group marks t h).filter (fun i => v+3*δ < pay t i)).card : ℝ) ≤
          ((n:ℝ)^(-a)/(T:ℝ)) * (group marks t h).card)
    (accuracy : ∀ t < T, ∀ i, estimate t i ≤ pay t i + δ)
    (threshold : ∀ t < T, ∀ i ∈ marks t, v+4*δ < estimate t i) :
    (∀ t ≤ T, ∀ i, tally marks t i < ⌈1/a⌉₊+1) ∧
      GoodGroups marks T ((n:ℝ)^(-a)/(T:ℝ)) :=
  finite_prefix_from_estimates_until hn hT le_rfl ha marks pay estimate coverage accuracy threshold

#print axioms finite_prefix_from_estimates_until

end Paper01.Upper.GroupedCutoff
