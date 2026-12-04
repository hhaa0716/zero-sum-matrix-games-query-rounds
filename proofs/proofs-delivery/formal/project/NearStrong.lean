import NearBoards
import HiddenPathValues

/-! Exact saddle certificate for the strong nested-column board. The row
player averages the marked rows. The column player takes one representative
at the lower endpoint of each nonempty threshold layer and averages them. -/
namespace Paper01.NearBoards
open Finset HiddenPath

private def uniformImage {r n : ℕ} (hr : 0 < r) (label : Fin r → Fin n) :
    Strategy (Fin n) where
  weight i := ∑ a, if label a = i then 1/(r:ℚ) else 0
  nonneg i := sum_nonneg fun a _ => by split_ifs <;> positivity
  total := by
    rw [sum_comm]
    have hn : (r:ℚ) ≠ 0 := by positivity
    simp [hn]

private theorem uniformImage_test {r n : ℕ} (hr : 0 < r) (label : Fin r → Fin n)
    (f : Fin n → ℚ) : payoff (uniformImage hr label) f =
      ∑ a, (1/(r:ℚ)) * f (label a) := by
  simp only [payoff, uniformImage, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem strong_value {n r : ℕ} {t : ℕ → ℕ} (ht : Thresholds n r t)
    (row col : Equiv.Perm (Fin n)) : HasValue (board r t row col true) (1/(r:ℚ)) := by
  classical
  have bound (a : Fin r) : t (a.val+1) < n := by
    rw [← ht.start]
    exact (ht.drop _ a.isLt).trans_le (ht.mono (Nat.zero_le _) a.isLt.le)
  let ρ := fun a : Fin r => row ⟨a.val,a.isLt.trans_le ht.fit⟩
  let κ := fun a : Fin r => col ⟨t (a.val+1),bound a⟩
  have one (j : Fin n) : ∃ a : Fin r, board r t row col true (ρ a) j = 1 := by
    by_cases shell : t r ≤ (col.symm j).val
    · obtain ⟨a,lo,up⟩ := ht.layer shell (col.symm j).isLt
      exact ⟨a,by simp [board_eq,ρ,lo,up,a.isLt]⟩
    · have hr := ht.positive
      let a : Fin r := ⟨r-1,by omega⟩
      have last : a.val+1 = r := by dsimp [a]; omega
      have tail := Nat.lt_of_not_ge shell
      refine ⟨a,?_⟩
      simp [board_eq,ρ,last,tail]
  have sampled (i : Fin n) (a : Fin r) :
      board r t row col true i (κ a) = if (row.symm i).val = a.val then 1 else 0 := by
    let z := (row.symm i).val
    have za : t r ≤ t (a.val+1) := ht.mono (by omega) (le_refl r)
    rw [board_eq]
    simp only [κ,Equiv.symm_apply_apply]
    congr 1
    apply propext
    change ((z < r ∧ t (z+1) ≤ t (a.val+1) ∧ t (a.val+1) < t z) ∨
        (True ∧ z+1 = r ∧ t (a.val+1) < t r)) ↔ z = a.val
    constructor
    · rintro (⟨hz,hlo,hhi⟩ | ⟨_,_,h⟩)
      · rcases lt_trichotomy z a.val with lt | eq | gt
        · have h := (ht.drop _ a.isLt).trans_le (ht.mono (show z+1 ≤ a.val by omega) a.isLt.le)
          omega
        · exact eq
        · have h := ht.mono (show a.val+1 ≤ z by omega) hz.le
          omega
      · omega
    · intro eq
      rw [eq]
      exact Or.inl ⟨a.isLt,le_rfl,ht.drop _ a.isLt⟩
  refine ⟨uniformImage ht.positive ρ,uniformImage ht.positive κ,?_,?_⟩
  · intro j
    rw [uniformImage_test]
    obtain ⟨a,ha⟩ := one j
    calc
      1/(r:ℚ) = (1/(r:ℚ)) * board r t row col true (ρ a) j := by rw [ha,mul_one]
      _ ≤ _ := single_le_sum (s := univ) (fun k _ => mul_nonneg (by positivity)
        (unit r t row col true (ρ k) j).1) (mem_univ a)
  · intro i
    rw [uniformImage_test]
    simp only [sampled,mul_ite,mul_one,mul_zero]
    by_cases h : (row.symm i).val < r
    · let a : Fin r := ⟨(row.symm i).val,h⟩
      have iffEq (k : Fin r) : (row.symm i).val = k.val ↔ a = k := by
        change a.val = k.val ↔ a = k
        exact Fin.ext_iff.symm
      simp [iffEq]
    · have none (a : Fin r) : (row.symm i).val ≠ a.val := by omega
      simp [none]

#print axioms strong_value
end Paper01.NearBoards
