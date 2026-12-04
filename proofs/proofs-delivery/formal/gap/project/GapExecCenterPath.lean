import GapExecCenter

/-! Bounds for the deterministic centers actually selected from successive
payoff records. No future nonemptiness or successful-tape premise occurs. -/
noncomputable section
open scoped BigOperators
open Finset
namespace Paper01.GapExecCenter
open Paper01.Upper Paper01.Upper.IntervalSolver
variable {n : ℕ} [NeZero n]

theorem next_estimates (s : ℕ → Fin n → ℝ) (t : ℕ) (b : ℝ) :
    (∀ i, (center s t b).val i = 0 → (center s (t+1) b).val i = 0) ∧
    GapNoise.divergence (center s (t+1) b).val (center s t b).val ≤
      GapEntropy.entropy (center s (t+1) b).val - GapEntropy.entropy (center s t b).val := by
  have hp := center_spec s t b
  have hq := domain_anti s b t (center_spec s (t+1) b).1
  have hc := (domain_properties s b t).2.1
  have hpos : ∀ p ∈ domain s b t, ∀ i, 0 ≤ p i :=
    fun _ hz => (domain_sub_simplex s b t hz).1
  exact ⟨fun _ => GapEntropy.center_support hc hpos hp.1 hq hp.2,
    GapEntropy.center_projection hc hpos hp.1 hq hp.2
      ((center s (t+1) b).property.2.trans (center s t b).property.2.symm)⟩

def Charges (p : ℕ → Mix (Fin n)) (t : ℕ) : Prop :=
  (∀ i, (p t).val i = 0 → (p (t+1)).val i = 0) ∧
  GapNoise.divergence (p (t+1)).val (p t).val ≤
    GapEntropy.entropy (p (t+1)).val - GapEntropy.entropy (p t).val

/-- Prefix causality transfers the fixed-record projection inequality to
the before/after information states of the two-batch protocol. -/
theorem running_charges (h : ℕ → FrontHistory.Hist n) (hi lo : ℝ)
    (pref : ∀ t, FrontHistory.Prefix t (h t) (h (t+1))) (t : ℕ) :
    Charges (fun j => xCenter (h j) j hi) t ∧ Charges (fun j => yCenter (h j) j lo) t := by
  obtain ⟨hx,hy⟩ := prefix_centers (pref t) hi lo
  constructor
  · simp only [Charges,hx]
    exact next_estimates (FrontHistory.Xscores (h (t+1))) t (-hi)
  · simp only [Charges,hy]
    exact next_estimates (h (t+1)).colPay t lo

omit [NeZero n] in
theorem charge_sum (p : ℕ → Mix (Fin n)) (T : ℕ) (hs : ∀ t<T, Charges p t) :
    ∑ t ∈ range T, GapNoise.divergence (p (t+1)).val (p t).val ≤ Real.log (n:ℝ) := by
  have he (K : ℕ) (hK : K ≤ T) :
      ∑ t ∈ range K, GapNoise.divergence (p (t+1)).val (p t).val ≤
        GapEntropy.entropy (p K).val - GapEntropy.entropy (p 0).val := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      have h1 := ih (by omega)
      have h2 := (hs k (by omega)).2
      linarith
  apply (he T le_rfl).trans
  have hlo := (GapEntropyTail.entropy_bounds (p 0).val (p 0).property.1 (p 0).property.2).1
  have hhi := (GapEntropyTail.entropy_bounds (p T).val (p T).property.1 (p T).property.2).2
  rw [Fintype.card_fin] at hlo
  change _ ≤ GapEntropy.entropy (p 0).val at hlo
  change GapEntropy.entropy (p T).val ≤ _ at hhi
  linarith

omit [NeZero n] in
theorem tail_le_divergence (p q : Mix (Fin n))
    (supp : ∀ i, p.val i = 0 → q.val i = 0) {u : ℝ} (hu : 1 ≤ u) :
    (u-1) * ∑ i, max (q.val i - Real.exp u * p.val i) 0 ≤
      GapNoise.divergence q.val p.val := by
  have h := GapEntropyTail.total_tail_le q.val p.val q.property.1 p.property.1 supp hu
  rw [GapEntropyTail.sum_term_eq _ _ (q.property.2.trans p.property.2.symm)] at h
  exact h

theorem running_kl (h : ℕ → FrontHistory.Hist n) (hi lo : ℝ)
    (pref : ∀ t, FrontHistory.Prefix t (h t) (h (t+1))) (T : ℕ) :
    (∑ t ∈ range T, GapNoise.divergence (xCenter (h (t+1)) (t+1) hi).val
      (xCenter (h t) t hi).val ≤ Real.log (n:ℝ)) ∧
    (∑ t ∈ range T, GapNoise.divergence (yCenter (h (t+1)) (t+1) lo).val
      (yCenter (h t) t lo).val ≤ Real.log (n:ℝ)) :=
  ⟨charge_sum (fun t => xCenter (h t) t hi) T (fun t _ => (running_charges h hi lo pref t).1),
   charge_sum (fun t => yCenter (h t) t lo) T (fun t _ => (running_charges h hi lo pref t).2)⟩

#print axioms running_charges
#print axioms running_kl
end Paper01.GapExecCenter
