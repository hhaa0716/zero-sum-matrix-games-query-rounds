import GapTierPartition
import GapTierMeasuredSum

/-! The shell masses and pool sizes used in the executed tier schedule.
The first pool carries total mass at most one. Each subsequent pool is
charged to the mass left outside the preceding prefix. -/
namespace Paper01.GapTierMeasured
open Finset GapTierCost GapTierPartition
open scoped Classical
noncomputable section

theorem shell_mass {J : Type*} [Fintype J] [DecidableEq J] {D : ℕ}
    (S : Fin D → Finset J) (u : J → ℝ) (hu : ∀ j, 0 ≤ u j) {a z B : ℝ}
    (fits : ∀ d ≤ D, (∑ j : J with j ∉ GapTierPartition.prefix S d, u j) ≤ mass a z B d)
    (i : Option (Fin D)) :
    (∑ j : J with block S j = i, u j) ≤ mass a z B (level i) :=
  local_mass S u hu _ fits i

theorem shell_mass_of_succ {J : Type*} [Fintype J] [DecidableEq J] {D : ℕ}
    (S : Fin D → Finset J) (u : J → ℝ) (hu : ∀ j, 0 ≤ u j)
    (total : ∑ j, u j ≤ 1) {a z B : ℝ}
    (fits : ∀ d : Fin D, (∑ j : J with j ∉ GapTierPartition.prefix S (d.val+1), u j) ≤ B/tier a z d)
    (i : Option (Fin D)) :
    (∑ j : J with block S j = i, u j) ≤ mass a z B (level i) := by
  refine shell_mass S u hu ?_ i
  intro d hd
  cases d with
  | zero =>
    apply le_trans _ total
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    exact fun j _ _ => hu j
  | succ d => exact fits ⟨d,by omega⟩

theorem raw_width {n : ℕ} {a B K : ℝ} (ha : 0<a) (hb : 0 ≤ B)
    (hk : 0 ≤ K) (hx : 0 < x n) (hy : 0 ≤ y n)
    (S : Fin (lastIndex a (x n/10)+1) → Finset (Fin n))
    (size : ∀ i, (S i).card ≤ draws K (tier a (x n/10) i) n) :
    (∑ i : Option (Fin (lastIndex a (x n/10)+1)),
      mass a (x n/10) B (level i) *
        Real.sqrt (Real.log (2*(Fintype.card {j // block S j = i}:ℝ)))) +
      Real.sqrt (Real.log 2) ≤ GapTierCost.width n a B K (lastIndex a (x n/10)) := by
  classical
  let z := x n/10
  let H := lastIndex a z
  have hz : 0<z := by dsimp [z]; positivity
  have sizes (i : Fin (H+1)) : (S i).card ≤ cap n a K H i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · apply (size 0).trans
      apply draws_mono hk hy
      change min (a * 2 ^ (0:ℕ)) z ≤ a
      simpa only [pow_zero,mul_one] using (min_le_left a z)
    · exact size j.succ
  apply (effective_width S _ (mass_nonneg ha.le hz.le hb) (cap n a K H) sizes).trans
  simpa only [Fintype.card_fin] using (sum_width (B:=B) (K:=K) ha hx).le

#print axioms raw_width
end
end Paper01.GapTierMeasured
