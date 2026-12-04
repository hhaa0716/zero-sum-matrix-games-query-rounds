import GapTierWidth

/-! Exact finite width identity, including the zero-layer transition. -/
namespace Paper01.GapTierMeasured
open Finset GapTierCost
noncomputable section

def mass (a z B : ℝ) : ℕ → ℝ
  | 0 => 1
  | d+1 => B / tier a z d

theorem mass_nonneg {a z B : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) (hb : 0 ≤ B)
    (d : ℕ) : 0 ≤ mass a z B d := by
  cases d with
  | zero => norm_num [mass]
  | succ d => exact div_nonneg hb (le_min (by positivity) hz)

def cap (n : ℕ) (a K : ℝ) (H : ℕ) : Fin (H+1) → ℕ :=
  Fin.cases (draws K a n) (fun i => draws K (tier a (x n/10) ((i:ℕ)+1)) n)

theorem sum_width {n : ℕ} {a B K : ℝ} (ha : 0 < a) (hx : 0 < x n) :
    let H := lastIndex a (x n/10)
    (∑ i : Fin (H+1), mass a (x n/10) B i *
      Real.sqrt (Real.log (2*(cap n a K H i:ℝ)))) +
      mass a (x n/10) B (H+1)*Real.sqrt (Real.log (2*(n:ℝ))) + Real.sqrt (Real.log 2) =
    GapTierCost.width n a B K H := by
  dsimp only
  have hz : 0 < x n /10 := by positivity
  rw [Fin.sum_univ_succ]
  simp only [cap,Fin.cases_zero,Fin.cases_succ,Fin.val_zero,Fin.val_succ,mass,one_mul]
  rw [final_tier ha hz]
  unfold GapTierCost.width
  rw [← Fin.sum_univ_eq_sum_range]
  congr 3
  apply sum_congr rfl
  intro i _
  rw [lower_tiers ha hz i.isLt]

#print axioms sum_width
end
end Paper01.GapTierMeasured
