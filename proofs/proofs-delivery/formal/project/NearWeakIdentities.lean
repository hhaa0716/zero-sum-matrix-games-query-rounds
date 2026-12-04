import NearWeak

/-! The two pure-response identities displayed for the weak board in
Section 10, for arbitrary mixed strategies. -/
namespace Paper01.NearBoards
open Finset HiddenPath.Search
variable {n r : ℕ} {t : ℕ → ℕ} [NeZero n]

/-- Column probability on the difference between the two nested rank prefixes. -/
def layerMass (t : ℕ → ℕ) (col : Equiv.Perm (Fin n)) (y : Mixed (Fin n)) (a : Fin r) : ℝ :=
  ∑ j, if t (a.val+1) ≤ (col.symm j).val ∧ (col.symm j).val < t a.val then y.weight j else 0

theorem weak_response_identities (h : Thresholds n r t) (row col : Equiv.Perm (Fin n))
    (x y : Mixed (Fin n)) :
    univ.inf' univ_nonempty (fun j => mean x (fun i => (board r t row col false i j : ℝ))) = 0 ∧
    univ.sup' univ_nonempty (fun i => mean y (fun j => (board r t row col false i j : ℝ))) =
      univ.sup' (show (univ : Finset (Fin r)).Nonempty from ⟨⟨0,h.positive⟩,mem_univ _⟩)
        (layerMass t col y) := by
  let a₀ : Fin r := ⟨0,h.positive⟩
  have hmarked (i : Fin n) (hi : (row.symm i).val < r) :
      mean y (fun j => (board r t row col false i j : ℝ)) =
        layerMass t col y ⟨(row.symm i).val,hi⟩ := by
    unfold mean layerMass
    apply sum_congr rfl
    intro j _
    by_cases layer : t ((row.symm i).val+1) ≤ (col.symm j).val ∧ (col.symm j).val < t (row.symm i).val
    · simp [board_eq,hi,layer]
    · simp [board_eq,hi,layer]
  have unmarked (i : Fin n) (hi : ¬ (row.symm i).val < r) :
      mean y (fun j => (board r t row col false i j : ℝ)) = 0 := by simp [mean,board_eq,hi]
  have hm (a : Fin r) : 0 ≤ layerMass t col y a := by
    apply sum_nonneg
    intro j _
    split_ifs
    · exact y.nonneg j
    · rfl
  constructor
  · apply le_antisymm
    · exact (inf'_le _ (mem_univ (col 0))).trans_eq (by simp [mean,weak_terminal h])
    · apply le_inf'
      intro j _
      apply sum_nonneg
      intro i _
      have nonnegative : (0:ℝ) ≤ (board r t row col false i j:ℝ) := by
        exact_mod_cast (unit r t row col false i j).1
      exact mul_nonneg (x.nonneg i) nonnegative
  · apply le_antisymm
    · apply sup'_le
      intro i _
      by_cases hi : (row.symm i).val < r
      · rw [hmarked i hi]
        exact le_sup' _ (mem_univ _)
      · rw [unmarked i hi]
        exact (hm a₀).trans (le_sup' _ (mem_univ a₀))
    · apply sup'_le
      intro a _
      let i : Fin n := row ⟨a.val,a.isLt.trans_le h.fit⟩
      have rank : (row.symm i).val = a.val := by simp [i]
      have eq := hmarked i (rank ▸ a.isLt)
      have same : (⟨(row.symm i).val,rank ▸ a.isLt⟩ : Fin r) = a := Fin.ext rank
      rw [same] at eq
      exact eq.symm.le.trans (le_sup' (fun i => mean y (fun j => (board r t row col false i j : ℝ)))
        (mem_univ i))

#print axioms weak_response_identities
end Paper01.NearBoards
