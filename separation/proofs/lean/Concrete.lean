import RatioFinal

/-! Direct specialization to the manuscript's (unrestricted) stopping model. -/
namespace Review.Manuscript
open Real Filter BinaryReduction.WholeWindow Complexity

theorem theorem20 :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D : InputClass,
      ∀ s : ℝ, 0 < s → s < 1 →
      c * (min ((n:ℝ)^2) (n/s^2) * (log (2+n*s^2) / log n)) ≤ Q n D .value s := by
  obtain ⟨c,hc,h⟩ := Complexity.sharp_centered_value
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn
  intro _ D s hs hu
  exact hn terminates sandwich D s hs hu

#check theorem20
#print axioms theorem20
#print Q
#print terminates
#print InputClass
#print Complexity.Exact
end Review.Manuscript
