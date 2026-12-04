import OutputMatch
import ZeroError

/-! The two payoff conventions at the start of paper 01, in the precise
types used by both the upper and lower bounds. -/
namespace Paper01.ManuscriptIdentities
open Finset Paper01.Upper Paper01.Upper.IntervalSolver
open OutputMatch ZeroError
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

def payoff (A : I → J → ℝ) (x : Mix I) (y : Mix J) := mean x (fun i => mean y (A i))
def rowRegret (A : I → J → ℝ) (x : Mix I) (y : Mix J) := hi A y - payoff A x y
def columnRegret (A : I → J → ℝ) (x : Mix I) (y : Mix J) := payoff A x y - lo A x

theorem regret_identity (A : I → J → ℝ) (x : Mix I) (y : Mix J) :
    0 ≤ rowRegret A x y ∧ 0 ≤ columnRegret A x y ∧
      fullGap A x y = rowRegret A x y + columnRegret A x y := by
  have row (i : I) : mean y (A i) ≤ hi A y := le_sup' (fun k => mean y (A k)) (mem_univ i)
  have col (j : J) : lo A x ≤ mean x (fun i => A i j) :=
    inf'_le (fun k => mean x (fun i => A i k)) (mem_univ j)
  have low := mean_mono y col
  rw [← mean_swap,mean_const] at low
  have high := mean_mono x row
  rw [mean_const] at high
  exact ⟨sub_nonneg.mpr high, sub_nonneg.mpr low,by
    change hi A y - lo A x = (hi A y - payoff A x y) + (payoff A x y - lo A x)
    ring⟩

theorem ordinary_iff (A : I → J → ℝ) (x : Mix I) (y : Mix J) (s : ℝ) :
    HiddenPath.Search.OrdinaryNash A (lowerModelStrategy x) (lowerModelStrategy y) s ↔
      rowRegret A x y ≤ s ∧ columnRegret A x y ≤ s := by
  change ((∀ i, mean y (A i) ≤ payoff A x y + s) ∧
    (∀ j, payoff A x y - s ≤ mean x (fun i => A i j))) ↔ _
  constructor
  · rintro ⟨r,c⟩
    have hr : hi A y ≤ payoff A x y+s := sup'_le _ _ (fun i _ => r i)
    have hc : payoff A x y-s ≤ lo A x := le_inf' _ _ (fun i _ => c i)
    exact ⟨sub_le_iff_le_add'.2 hr,by unfold columnRegret; linarith⟩
  · rintro ⟨r,c⟩
    change hi A y - payoff A x y ≤ s at r
    change payoff A x y - lo A x ≤ s at c
    exact ⟨fun i => (show mean y (A i) ≤ hi A y from le_sup' (fun k => mean y (A k)) (mem_univ i)).trans (by linarith),
      fun j => (show payoff A x y-s ≤ lo A x by linarith).trans (inf'_le (fun k => mean x (fun i => A i k)) (mem_univ j))⟩

end
end Paper01.ManuscriptIdentities
