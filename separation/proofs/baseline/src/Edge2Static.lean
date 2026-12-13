import Edge2Game
import Edge2Spread

namespace Edge2
open MeasureTheory Paper01.Adaptive Paper01.PathCollision Paper01.Upper.IntervalSolver
noncomputable section
variable {m n d l : ℕ} {s π ε u : ℝ}
theorem staticBound (hm : 0 < m) (hs : 0 < s) (hs' : s ≤ 1/48) (hπ : Strict π)
    (he : 0 < ε) (small : ε ≤ (1/24)^2 / (1+576*s^2)^d) (hl : 144 ≤ l)
    (hscale : 8 ≤ (l:ℝ)*s^2*ε) (n : ℕ) :
    let P := priorLaw m n s π
    E P (fun B => flag (bad s d B)) ≤
      E P (fun B => flag (¬Balanced s B)) + spreadError n m l ε := by
  intro P
  have p (B : Board m n) :
      flag (bad s d B) ≤ flag (¬Balanced s B) + flag (¬diffuse s d B) := by
    by_cases h : Balanced s B
    · rw [flag_no (not_not.mpr h),zero_add]
      by_cases g : diffuse s d B
      · have good : ¬bad s d B := fun no => no ⟨h,fun y => g y.val y.property⟩
        rw [flag_no good];exact flag_nn _
      rw [flag_yes g];exact flag_le _
    rw [flag_yes h]
    exact (flag_le _).trans (le_add_of_nonneg_right (flag_nn _))
  have hp : Dist P := densityDist hs (by linarith) (fun _ => hπ)
  have hh := hp.mono p
  rw [E_add] at hh
  exact hh.trans (add_le_add le_rfl (diffusion hm hs hs' hπ he small hl hscale n))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem staticLower (hm : 0 < m) (hsz : 2*m ≤ n) (hd : 0 < d)
    (hs : 0 < s) (hs' : s ≤ 1/48) (hu : 0 ≤ u) (hπ : Strict π)
    (he : 0 < ε) (small : ε ≤ (1/24)^2 / (1+576*s^2)^d) (hl : 144 ≤ l)
    (hscale : 8 ≤ (l:ℝ)*s^2*ε)
    (value : allowance s π u m d + (E (priorLaw m n s π) (fun B => flag (¬Balanced s B)) +
      spreadError n m l ε) ≤ 5/12)
    {Q : ℝ} {R : ℕ} {ask : Ω → Rule (Cell n) ℚ}
    {out : Ω → Transcript (Cell n) ℚ → Mix (Fin n)} (ok : Meets μ s Q R ask out) :
    (m:ℝ)*d/8 ≤ Q :=
  strategyLower hm hsz hd hs (by linarith) hu hπ
    ((add_le_add le_rfl (staticBound hm hs hs' hπ he small hl hscale n)).trans value) ok

#print axioms staticLower
end
end Edge2
