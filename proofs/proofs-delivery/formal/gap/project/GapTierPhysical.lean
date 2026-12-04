import GapTierTrial
import GapExecCenterActual
import GapExecLayout
import GapTierParams

/-! The row and column entropy centres are computed from the actual cuts.
The finite sum of the additional tier sizes is the exact query-pool width.
No padded outcomes enter the local polytopes used by the saddle solver. -/
namespace Paper01.GapTierPhysical
open Finset GapTierTrial GapTierCost
noncomputable section

def make {n H : ℕ} {eps K : ℝ} [NeZero n]
    (ds : Fin (H+1) → ℕ) (b : Fin (H+1) → ℝ)
    (hd : 0 < ds 0) (hb : ∀ i, 0 ≤ b i) (hk : 0 < cut K n)
    (hds : ds 0 ≤ small eps K n)
    (hl : GapExecLayout.total (fun i : Fin H => ds i.succ) ≤ layers K n * large K n) :
    Scheme n eps K where
  smallCount := ds 0
  extraCount := GapExecLayout.total (fun i : Fin H => ds i.succ)
  cutCount := cut K n
  horizon := steps K n
  centers := GapExecCenter.rule (error n)
  solver := GapExecSolver.strategies (GapExecLayout.tier (fun i : Fin H => ds i.succ)) b hd hb
  cut_pos := hk
  small_bound := hds
  extra_bound := hl
  cut_bound := le_rfl
  horizon_bound := le_rfl

open GapTierParams in
theorem scale_lower {n : ℕ} {eps K : ℝ} (p : Numbers eps K n) (i : ℕ) : 2 ≤ scale eps n i := by
  change 2 ≤ min (a eps n * (2:ℝ)^i) (x n/10)
  exact le_min (p.min_scale.trans (le_mul_of_one_le_right
    (by linarith [p.min_scale] : 0 ≤ a eps n) (one_le_pow₀ (by norm_num)))) (p.min_scale.trans p.actual_scale.le)

abbrev amount (eps K : ℝ) (n : ℕ) (j : Fin (GapTierParams.H eps n+1)) :=
  GapTierParams.ds eps K n j.val

abbrev level (eps : ℝ) (n : ℕ) (j : Fin (GapTierParams.H eps n+1)) :=
  GapTierParams.scale eps n j.val

abbrev tail (eps : ℝ) (n : ℕ) (j : Fin (GapTierParams.H eps n+1)) :=
  GapTierParams.B eps n / level eps n j

theorem tails_nonneg {n : ℕ} {eps K : ℝ} (p : GapTierParams.Numbers eps K n)
    (j : Fin (GapTierParams.H eps n+1)) : 0 ≤ tail eps n j :=
  div_nonneg (by linarith [p.B_one]) (by linarith [scale_lower p j.val] : 0 ≤ level eps n j)

def scheme {n : ℕ} [NeZero n] {eps K : ℝ} (p : GapTierParams.Numbers eps K n) :
    Scheme n eps K :=
  make (amount eps K n) (tail eps n) (p.sizes_pos 0) (tails_nonneg p)
    p.line_pos p.base_count.le p.extra_bound

end
end Paper01.GapTierPhysical
