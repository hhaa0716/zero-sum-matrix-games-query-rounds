import HybBase
namespace Matched.Center
open Finset Real
noncomputable section

private theorem hellDiff {α : Type} [Fintype α] (p : Law α) {f g h : α → ℝ}
    {a : ℝ} (le : ∀ x, |f x-g x| ≤ a*h x) :
    |p.E f - p.E g| ≤ a * p.E h := by
  rw [Law.sub,←Law.smul,Law.E,Law.E]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro x _
  rw [abs_mul,abs_of_nonneg (p.nn x)]
  exact mul_le_mul_of_nonneg_left (le x) (p.nn x)

private theorem hellCut {H h : ℝ} (hH : 0 < H) (hh : 0 ≤ h) :
    1-cut H h ≤ 4/H * min (H/4) h := by
  rcases le_total (H/4) h with a|a
  · rw [min_eq_left a,show 4/H * (H/4) = 1 by field_simp]
    exact sub_le_self _ (cut_nonneg _ _)
  · rw [min_eq_right a]
    exact (cut_loss hH hh).trans_eq (by ring)

private theorem hellDiscount {n N : ℕ} {S : Finset (Cell n)} {H : ℝ} {t : DT n}
    (ok : Ok S N t) (hH : 0 < H) (v : Row n) (A : Board n) :
    |eval t A - eval (weighted v H S t) A| ≤
    4/H * min (H/4) (charge v (observed S t A)) := by
  induction ok with
  | @done S q z hz =>
    rw [weighted,eval,eval,observed,show z - z * cut H (charge v S) = z * (1-cut H (charge v S)) by ring]
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (cut_le_one hH (charge_ge v S)))]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr (cut_le_one hH (charge_ge v S))) hz).trans
      (hellCut hH (charge_ge v S))
  | read hc _ _ il it =>
    rw [weighted,eval,eval,observed]
    split
    · exact il
    · exact it

theorem charge_weight {ι : Type} [Fintype ι] {n N : ℕ} {θ H : ℝ} {t : DT n}
    (b : ι → ℝ) (p : Law ι) (ok : Ok ∅ N t) (hH : 0 < H) :
    |(priorLaw n b p θ).E (eval t) - priorPay b p θ (fun v => eval (weighted v H ∅ t))| ≤
    4/H * priorPay b p θ (fun v A => min (H/4) (charge v (observed ∅ t A))) := by
  simp only [priorLaw,priorPay,pay,Law.average]
  apply hellDiff
  intro z
  apply hellDiff
  intro a
  apply hellDiff
  intro A
  exact hellDiscount ok hH _ A

#print axioms charge_weight
end
end Matched.Center

