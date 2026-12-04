import RankCheck.PivotAlgorithm

namespace RankCheck.PivotAlgorithm
open Matrix Finset RankCheck.Pivot

variable {U V : Type} [Fintype U] [Fintype V]

private theorem scan_bound (sol : Solver U V) (k : ℕ) (rows : Fin k → U) (cols : Fin k → V)
    (saved : Matrix U V ℝ) :
    let o := sol.solve (prediction saved rows cols)
    (supportScan o.row.val o.col.val).card ≤ (Fintype.card U + Fintype.card V) * (k+1) := by
  let K := prediction saved rows cols
  have hk : (show Matrix U V ℝ from K).rank ≤ k := by simpa using rank_prediction_le saved rows cols
  let o := sol.solve K
  calc
    _ ≤ _ := supportScan_card o.row.val o.col.val
    _ ≤ (k+1) * Fintype.card V + Fintype.card U * (k+1) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ ((sol.rowSize K).trans (Nat.add_le_add_right hk 1)))
        (Nat.mul_le_mul_left _ ((sol.colSize K).trans (Nat.add_le_add_right hk 1)))
    _ = _ := by ring

/-- Both resource caps hold on every matrix, including those outside the
rank promise. The cap is thus deterministic and per run. -/
theorem build_resources (sol : Solver U V) (A : U × V → ℝ) (fuel : ℕ) :
    ∀ (k : ℕ) (rows : Fin k → U) (cols : Fin k → V) (saved : Matrix U V ℝ),
      let e := execute A (build sol fuel k rows cols saved)
      e.rounds ≤ 2*fuel ∧ e.cost ≤ fuel*((Fintype.card U + Fintype.card V)*(k+fuel+2)) := by
  classical
  induction fuel with
  | zero =>
    intro k rows cols saved
    simp [build, execute]
  | succ f ih =>
    intro k rows cols saved
    let N := Fintype.card U + Fintype.card V
    let K := prediction saved rows cols
    let o := sol.solve K
    let s := supportScan o.row.val o.col.val
    let M := N * (k + (f+1) + 2)
    have hs : s.card ≤ N * (k+1) := scan_bound sol k rows cols saved
    have hboth : s.card + N ≤ M := calc
      s.card + N ≤ N * (k+1) + N := Nat.add_le_add_right hs N
      _ = N * ((k+1)+1) := (Nat.mul_succ N (k+1)).symm
      _ ≤ M := Nat.mul_le_mul_left N (by omega)
    have htot : (f+1)*M = M + f*M := by ring
    dsimp only
    rw [build, execute]
    dsimp only
    split_ifs with hb
    · let a := Classical.choose hb
      have hcross : (cross a).card ≤ N := by simpa [N, Nat.add_comm] using cross_card a
      have hr := ih (k+1) (appendLabel rows a.1 ∘ nextLabels k)
        (appendLabel cols a.2 ∘ nextLabels k) (insertCross saved a (mask (cross a) A))
      have heq : N * (k+1+f+2) = M := by congr 1; omega
      let rest := execute A (build sol f (k+1) (appendLabel rows a.1 ∘ nextLabels k)
        (appendLabel cols a.2 ∘ nextLabels k) (insertCross saved a (mask (cross a) A)))
      change rest.rounds ≤ 2*f ∧ rest.cost ≤ f*(N*(k+1+f+2)) at hr
      rw [heq] at hr
      change (rest.rounds+1)+1 ≤ 2*(f+1) ∧ s.card + ((cross a).card + rest.cost) ≤ (f+1)*M
      constructor
      · omega
      · rw [htot, ← Nat.add_assoc]
        exact Nat.add_le_add ((Nat.add_le_add_left hcross _).trans hboth)
          hr.2
    · change 0+1 ≤ 2*(f+1) ∧ s.card + 0 ≤ (f+1)*M
      rw [htot]
      omega

end RankCheck.PivotAlgorithm
