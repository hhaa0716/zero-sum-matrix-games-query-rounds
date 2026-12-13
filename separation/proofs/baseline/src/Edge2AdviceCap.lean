import Edge2Tree

/-! Truncation counts distinct queried bits only. The threshold need not be
an integer. Outputs on all paths at or below the threshold are unchanged. -/
namespace Edge2.Advice
open Finset
noncomputable section
variable {m n : ℕ}
abbrev Seen (m n : ℕ) := Finset (Fin m × Fin n)
def stop (C : ℝ) : Seen m n → Tree m n → Tree m n
  | _,.done y => .done y
  | X,.ask i j k =>
      if ((insert (i,j) X).card:ℝ) ≤ C then
        .ask i j (fun b => stop C (insert (i,j) X) (k b))
      else .done (fun _ => 0)
theorem cap {C : ℝ} (t : Tree m n) (B : Board m n) (X : Seen m n)
    (h : (X.card:ℝ) ≤ C) :
    ((X ∪ cells B (stop C X t)).card : ℝ) ≤ C ∧
    (((X ∪ cells B t).card:ℝ) ≤ C → answer B (stop C X t) = answer B t) := by
  induction t generalizing X with
  | done y => simp [stop,cells,h]
  | ask i j k ih =>
    have eq (Y : Seen m n) : X ∪ insert (i,j) Y = insert (i,j) X ∪ Y := by
      ext
      simp only [mem_union,mem_insert]
      tauto
    rw [stop]
    split
    · rename_i ok
      rw [cells,cells,answer,answer,eq,eq]
      exact ih _ _ ok
    rename_i bad
    refine ⟨by simpa [cells] using h,?_⟩
    intro hj
    rw [cells,eq] at hj
    exact False.elim (bad ((Nat.cast_le.mpr (card_le_card subset_union_left)).trans hj))
theorem truncate {C : ℝ} (hc : 0 ≤ C) (t : Tree m n) :
    ∃ u : Tree m n, ∀ B : Board m n,
      ((cells B u).card:ℝ) ≤ C ∧
      (((cells B t).card:ℝ) ≤ C → answer B u = answer B t) := by
  refine ⟨stop C ∅ t,fun B => ?_⟩
  simpa using cap t B ∅ (by simpa using hc : (((∅ : Seen m n).card):ℝ) ≤ C)
#print axioms truncate
end
end Edge2.Advice