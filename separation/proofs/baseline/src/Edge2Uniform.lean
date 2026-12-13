import Edge2Fine
import Edge2SmoothLaw
import Edge2Counts

namespace Edge2
open MeasureTheory Paper01.Adaptive Paper01.PathCollision Paper01.Upper.IntervalSolver
noncomputable section
variable {m n d l k : ℕ} {s π ε u : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The finite bound has no probabilistic or algorithmic hypotheses beyond
performance of the given strategy solver on binary matrices. -/
theorem uniformLower (hm : 0 < m) (hsz : 2*m ≤ n) (hd : 0 < d) (hk : 0 < k)
    (hs : 0 < s) (hs' : s ≤ 1/48) (hu : 0 ≤ u) (hπ : Strict π)
    (he : 0 < ε) (small : ε ≤ (1/24)^2 / (1+576*s^2)^d) (hl : 144 ≤ l)
    (hscale : 8 ≤ (l:ℝ)*s^2*ε)
    (numeric : allowance s π u m d +
      (min (hullError m n k s π) (smoothError m n k s π) + spreadError n m l ε) ≤ 5/12)
    {Q : ℝ} {R : ℕ} {ask : Ω → Rule (Cell n) ℚ}
    {out : Ω → Transcript (Cell n) ℚ → Mix (Fin n)} (ok : Meets μ s Q R ask out) :
    (m:ℝ)*d/8 ≤ Q := by
  have hb := le_min (hullBound hs (by linarith) hπ hk m n)
    (smoothBound hs (by linarith) hπ hk m (by omega : 0 < n))
  simp only [failureEq] at hb
  exact staticLower hm hsz hd hs hs' hu hπ he small hl hscale
    ((add_le_add le_rfl (add_le_add hb le_rfl)).trans numeric) ok

#print axioms uniformLower
end
end Edge2
