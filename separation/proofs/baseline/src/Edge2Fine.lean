import Edge2Static
import Edge2HullLaw

namespace Edge2
open MeasureTheory Paper01.Adaptive Paper01.PathCollision Paper01.Upper.IntervalSolver
noncomputable section
variable {m n d l k : ℕ} {s π ε u : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem failureEq (s : ℝ) (B : Board m n) : failed s B ↔ ¬ Balanced s B := by
  apply not_congr
  constructor
  · rintro ⟨y,hy,h⟩
    exact ⟨⟨y,hy⟩,h⟩
  · rintro ⟨y,h⟩
    exact ⟨y.val,y.property,h⟩

/-- All remaining assumptions apart from actual algorithm performance are
explicit inequalities on the free numerical parameters. -/
theorem fineLower (hm : 0 < m) (hsz : 2*m ≤ n) (hd : 0 < d) (hk : 0 < k)
    (hs : 0 < s) (hs' : s ≤ 1/48) (hu : 0 ≤ u) (hπ : Strict π)
    (he : 0 < ε) (small : ε ≤ (1/24)^2 / (1+576*s^2)^d) (hl : 144 ≤ l)
    (hscale : 8 ≤ (l:ℝ)*s^2*ε)
    (numeric : allowance s π u m d + (hullError m n k s π + spreadError n m l ε) ≤ 5/12)
    {Q : ℝ} {R : ℕ} {ask : Ω → Rule (Cell n) ℚ}
    {out : Ω → Transcript (Cell n) ℚ → Mix (Fin n)} (ok : Meets μ s Q R ask out) :
    (m:ℝ)*d/8 ≤ Q := by
  have hb := hullBound hs (by linarith) hπ hk m n
  simp only [failureEq] at hb
  exact staticLower hm hsz hd hs hs' hu hπ he small hl hscale
    ((add_le_add le_rfl (add_le_add hb le_rfl)).trans numeric) ok

#print axioms fineLower
end
end Edge2
