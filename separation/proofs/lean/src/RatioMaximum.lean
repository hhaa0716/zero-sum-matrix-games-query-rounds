import RatioCore

namespace Review.Manuscript.Ratio
open Real Filter BinaryReduction.WholeWindow
noncomputable section

/-- The interval is open at both ends. Supremum is taken in ℝ. -/
def ratios (n : ℕ) (D : InputClass) (t : BinaryReduction.WholeWindow.Task) : Set ℝ :=
  (fun s => Q n D t s / Q n D .value s) '' Set.Ioo 0 1

/-- Simultaneous constants for both matrix classes and for both output tasks.
    Includes a witness for the lower bound. No attainment of the supremum
    itself is asserted. -/
def MaximumSeparation : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D t, (t = .gap ∨ t = .both) →
    let s := (n:ℝ)^(-(1/4:ℝ))
    0 < s ∧ s < 1 ∧
    c * log n ≤ Q n D t s / Q n D .value s ∧
    Q n D t s / Q n D .value s ≤ sSup (ratios n D t) ∧
    sSup (ratios n D t) ≤ C * log n ∧
    ∀ r : ℝ, 0 < r → r < 1 → Q n D t r / Q n D .value r ≤ C * log n

theorem maximum_of_value_bound (hb : ValueBound) : MaximumSeparation := by
  obtain ⟨c,hc,a⟩ := ratio_lower
  obtain ⟨C,hC,b⟩ := ratio_upper hb
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [a,b] with n ha hb'
  intro nz D t ht
  let s := (n:ℝ)^(-(1/4:ℝ))
  obtain ⟨hs,hu,hq⟩ := ha
  have hmem : Q n D t s / Q n D .value s ∈ ratios n D t := ⟨s,⟨hs,hu⟩,rfl⟩
  have ub : ∀ q ∈ ratios n D t, q ≤ C * log n := by
    rintro q ⟨r,⟨hr,hr'⟩,rfl⟩
    exact hb' D t ht r hr hr'
  exact ⟨hs,hu,hq D t ht,le_csSup ⟨C * log n,ub⟩ hmem,csSup_le ⟨_,hmem⟩ ub,hb' D t ht⟩

#print axioms maximum_of_value_bound
end
end Review.Manuscript.Ratio