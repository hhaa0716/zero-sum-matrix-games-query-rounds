import GapNoise
import GapNoiseTree

/-! A posterior may depend arbitrarily on the most recent observation.
The one-step concentration assumptions concern only the predictable prior
and coordinatewise conditional moments of the sampled observations. -/

namespace Paper01.GapNoiseMain
noncomputable section
open Finset GapNoise GapNoiseTree
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem path_bound (P : Kernel κ) (p : List κ → ι → ℝ)
    (q e : List κ → κ → ι → ℝ) (lam v K α : ℝ) (T : ℕ)
    (hα : 0 < α)
    (hp : ∀ h i, 0 ≤ p h i) (hp1 : ∀ h, ∑ i, p h i = 1)
    (hq : ∀ h a i, 0 ≤ q h a i) (hq1 : ∀ h a, ∑ i, q h a i = 1)
    (hs : ∀ h a i, 0 < q h a i → 0 < p h i)
    (hplus : ∀ h i, ∑ a, P.w h a * Real.exp (lam * e h a i) ≤ Real.exp v)
    (hminus : ∀ h i, ∑ a, P.w h a * Real.exp (-(lam * e h a i)) ≤ Real.exp v)
    (hb : ∀ h : List κ, h.length = T →
      acc (fun r a => divergence (q r a) (p r)) h ≤ K) :
    mean P (fun h => if K + (T : ℝ)*(v + Real.log 2) + Real.log (1/α) ≤
        lam * acc (fun r a => |score (q r a) (e r a)|) h then 1 else 0) T [] ≤ α := by
  apply posterior_tail P (fun h a => symMoment (p h) (e h a) lam)
    (fun h a => score (q h a) (e h a)) (fun h a => divergence (q h a) (p h))
    lam v K α T hα
  · exact fun h a => symMoment_pos (hp h) (hp1 h) _ _
  · exact fun h => conditional_moment (hp h) (hp1 h) (hplus h) (hminus h)
  · exact fun h a => posterior_edge (hp h) (hq h a) (hp1 h) (hq1 h a) (hs h a) lam
  · exact hb

#print axioms path_bound
end
end Paper01.GapNoiseMain
