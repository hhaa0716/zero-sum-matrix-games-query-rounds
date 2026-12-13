import G4Sign

/-! General one-observation feedback laws specified conditionally on the public history. -/
namespace Review.Manuscript.Observed
open Paper01 Paper01.PathCollision Complexity Batch2 Finset MeasureTheory
open scoped Classical
noncomputable section
variable {n : ℕ}

def Valid (M : Loss n) (K : Past n → Cell n → Measure ℝ) : Prop :=
  ∀ h c, IsProbabilityMeasure (K h c) ∧
    (∀ᵐ r ∂(K h c), |r| ≤ 1) ∧
    Integrable (fun r => r) (K h c) ∧
    (∫ r, r ∂(K h c)) = M c.1 c.2

def rawScore [NeZero n] (alg : Strategy n) (M : Loss n) (s : ℝ)
    (K : Past n → Cell n → Measure ℝ) : ℕ → Past n → ℝ
  | 0,h => if gap M (alg h) ≤ s then 1 else 0
  | b+1,h => E (move (alg h)) fun c =>
      ∫ r, rawScore alg M s K b ((c,r)::h) ∂(K h c)

end
end Review.Manuscript.Observed
