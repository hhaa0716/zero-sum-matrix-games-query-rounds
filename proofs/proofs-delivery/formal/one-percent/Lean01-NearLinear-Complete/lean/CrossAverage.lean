import IntervalSolver

/-! Averaging a sequence of cross-game certificates.  The hypothesis permits
each pure action its own exceptional phase. -/

namespace BinaryReduction.CrossAverage

open Finset Paper01.Upper.IntervalSolver

variable {T : ℕ} [NeZero T] {I J : Type*} [Fintype I] [Fintype J]

noncomputable def phaseMean (a : Fin T → ℝ) : ℝ := (∑ t, a t) / T

omit [NeZero T] in
private theorem phaseMean_sub (a b : Fin T → ℝ) :
    phaseMean (fun t => a t - b t) = phaseMean a - phaseMean b := by
  simp [phaseMean, sum_sub_distrib, sub_div]

/-- An average of bona fide strategies is again a mixed strategy. -/
noncomputable def phaseMix (x : Fin T → Mix I) : Mix I :=
  ⟨fun i => (∑ t, (x t).val i) / T,
   fun i => div_nonneg (sum_nonneg fun t _ => (x t).property.1 i) (by positivity),
   by
     simp only [div_eq_mul_inv, ← sum_mul]
     rw [sum_comm]
     simp [(fun t => (x t).property.2), NeZero.ne T]⟩

theorem mean_phaseMix (x : Fin T → Mix I) (f : I → ℝ) :
    mean (phaseMix x) f = phaseMean (fun t => mean (x t) f) := by
  unfold phaseMean mean phaseMix
  simp only
  simp_rw [div_mul_eq_mul_div, sum_mul]
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  simp only [sum_mul]

/-- If at most one summand exceeds δ, and each summand is at most one,
the uniform mean exceeds δ by at most 1/T. -/
theorem one_exception (a : Fin T → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (bound : ∀ t, a t ≤ 1)
    (unique : ∀ t u, δ < a t → δ < a u → t = u) :
    phaseMean a ≤ δ + 1 / T := by
  classical
  obtain ⟨u, hu⟩ : ∃ u : Fin T, ∀ t, t ≠ u → a t ≤ δ := by
    by_cases h : ∃ t, δ < a t
    · obtain ⟨u, hu⟩ := h
      exact ⟨u, fun t hn => le_of_not_gt (fun ht => hn (unique t u ht hu))⟩
    · exact ⟨0, fun t _ => le_of_not_gt (fun ht => h ⟨t, ht⟩)⟩
  have hsum := sum_le_sum (s := (univ : Finset (Fin T)))
    (g := fun t => δ + if t = u then (1 : ℝ) else 0)
    (fun t _ => show a t ≤ _ by
      by_cases h : t = u
      · simp only [h, if_true]
        linarith [bound u]
      · simpa [h] using hu t h)
  have hn : (0 : ℝ) < T := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne T)
  have hs : (∑ t, a t) ≤ T * δ + 1 := by
    simpa [sum_add_distrib] using hsum
  unfold phaseMean
  apply (div_le_iff₀ hn).mpr
  calc _ ≤ (T:ℝ) * δ + 1 := hs
       _ = (δ + 1/(T:ℝ)) * T := by field_simp

/-- If each pure action violates its phase's estimate by more than δ in
at most one phase, the reported mean estimates the true value. The returned
strategies also certify the endpoints of the reported interval. -/
theorem cross_average (A : I → J → ℝ) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (x : Fin T → Mix I) (y : Fin T → Mix J) (w : Fin T → ℝ)
    (hw : ∀ t, w t ∈ Set.Icc (0:ℝ) 1) (δ : ℝ) (hδ : 0 ≤ δ)
    (rowOnce : ∀ i t u, w t + δ < mean (y t) (A i) →
      w u + δ < mean (y u) (A i) → t = u)
    (colOnce : ∀ j t u, mean (x t) (fun i => A i j) < w t - δ →
      mean (x u) (fun i => A i j) < w u - δ → t = u) :
    lower A (phaseMix x) (phaseMean w - (δ + 1/T)) ∧
      upper A (phaseMix y) (phaseMean w + (δ + 1/T)) ∧
      |phaseMean w - gameValue A| ≤ δ + 1/T := by
  have lo : lower A (phaseMix x) (phaseMean w - (δ + 1/T)) := by
    intro j
    let b (t : Fin T) := mean (x t) (fun i => A i j)
    have zero (t) : 0 ≤ b t := by
      simpa [b] using mean_mono (x t) (fun i => (hA i j).1)
    have h := one_exception (fun t => w t - b t) δ hδ
      (fun t => by linarith [(hw t).2, zero t])
      (fun t u ht hu => colOnce j t u (by change b t < w t - δ; linarith)
        (by change b u < w u - δ; linarith))
    rw [phaseMean_sub] at h
    rw [mean_phaseMix]
    change phaseMean w - _ ≤ phaseMean b
    linarith
  have hi : upper A (phaseMix y) (phaseMean w + (δ + 1/T)) := by
    intro i
    let b (t : Fin T) := mean (y t) (A i)
    have one (t) : b t ≤ 1 := by
      simpa [b] using mean_mono (y t) (fun j => (hA i j).2)
    have h := one_exception (fun t => b t - w t) δ hδ
      (fun t => by linarith [(hw t).1, one t])
      (fun t u ht hu => rowOnce i t u (by change w t + δ < b t; linarith)
        (by change w u + δ < b u; linarith))
    rw [phaseMean_sub] at h
    rw [mean_phaseMix]
    change phaseMean b ≤ _
    linarith
  obtain ⟨h1,h2⟩ := bounds_value lo hi
  exact ⟨lo, hi, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- The restricted set at a given phase contains the seed and every earlier
violator. The final phase therefore needs no subsequent whole-line sweep. -/
def retained (seed : Set I) (viol : Fin T → Set I) (t : Fin T) : Set I :=
  seed ∪ {i | ∃ u, u < t ∧ i ∈ viol u}

omit [Fintype I] [NeZero T] in
theorem retained_once (seed : Set I) (viol : Fin T → Set I)
    (safe : ∀ t i, i ∈ retained seed viol t → i ∉ viol t) :
    ∀ i t u, i ∈ viol t → i ∈ viol u → t = u := by
  intro i t u ht hu
  rcases lt_trichotomy t u with h | h | h
  · exact (safe u i (Or.inr ⟨t, h, ht⟩) hu).elim
  · exact h
  · exact (safe t i (Or.inr ⟨u, h, hu⟩) ht).elim

/-- It suffices to check each phase's inequalities on its own retained sets.
No hypothesis about the estimates of previously unseen actions is required. -/
theorem cross_average_from_retention (A : I → J → ℝ)
    (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (x : Fin T → Mix I) (y : Fin T → Mix J) (w : Fin T → ℝ)
    (hw : ∀ t, w t ∈ Set.Icc (0:ℝ) 1) (δ : ℝ) (hδ : 0 ≤ δ)
    (rowSeed : Set I) (colSeed : Set J)
    (rowSafe : ∀ t i, i ∈ retained rowSeed (fun u => {i | w u + δ < mean (y u) (A i)}) t →
      mean (y t) (A i) ≤ w t + δ)
    (colSafe : ∀ t j, j ∈ retained colSeed (fun u => {j | mean (x u) (fun i => A i j) < w u - δ}) t →
      w t - δ ≤ mean (x t) (fun i => A i j)) :
    lower A (phaseMix x) (phaseMean w - (δ + 1/T)) ∧
      upper A (phaseMix y) (phaseMean w + (δ + 1/T)) ∧
      |phaseMean w - gameValue A| ≤ δ + 1/T := by
  apply cross_average A hA x y w hw δ hδ
  · exact retained_once rowSeed (fun u => {i | w u + δ < mean (y u) (A i)})
      (fun t i hi => not_lt_of_ge (rowSafe t i hi))
  · exact retained_once colSeed (fun u => {j | mean (x u) (fun i => A i j) < w u - δ})
      (fun t j hj => not_lt_of_ge (colSafe t j hj))

#print axioms cross_average
#print axioms cross_average_from_retention

end BinaryReduction.CrossAverage
