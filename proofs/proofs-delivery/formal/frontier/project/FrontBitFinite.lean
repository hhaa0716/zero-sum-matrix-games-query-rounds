import FrontBitFiniteCore
import FrontBitWitness

/-! At all sufficiently large block dimensions, every capped-batch solver
of any of the three tasks on binary boards pays the same polynomial budget. -/
namespace Paper01.FrontBitFinite
open MeasureTheory BinaryReduction.WholeWindow

theorem threshold (h L : ℕ) (hh : 0 < h) (hL : 0 < L) (s : ℝ)
    (hs : s < 1/(2*(h:ℝ)*((h:ℝ)*L+1))) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ (hm : 2 ≤ m) (R : ℕ) (_hr : R ≤ h*L) (t : Task) (q : ℝ)
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      let n := FrontBitSpec.size h L m
      letI : NeZero n := ⟨(FrontBitSpec.size_pos hh (by omega : 0 < m)).ne'⟩
      HasAlgorithm (n:=n) μ .binary t s R q → (m:ℝ)^L*m/288 ≤ q := by
  obtain ⟨M,base⟩ := from_hard h L hh hL s hs
  refine ⟨M,?_⟩
  intro m hm hm2 R hr t q Ω _ μ _
  exact base m hm hm2 R t q μ (FrontBitWitness.hard h L m R hh hL hm2 hr s hs)

#print axioms threshold
end Paper01.FrontBitFinite
