import JointTwoLine

/-! The grid corollary in Appendix J.4.1. Both actions and the exact
value are obtained from the same two batches of rational answers. -/
namespace RankCheck.TwoLines
open Paper01.Adaptive Paper01.Upper.IntervalSolver
open scoped Classical
noncomputable section

private theorem grid_order {a b h : ℕ} (hh : 0 < (h : ℝ))
    (hd : (a : ℝ) / h - (b : ℝ) / h < 1 / h) :
    (a : ℝ) / h ≤ (b : ℝ) / h := by
  rw [← sub_div] at hd
  have hsub := (div_lt_div_iff_of_pos_right hh).mp hd
  have hnat : a < b + 1 := by
    exact_mod_cast (show (a : ℝ) < (b : ℝ) + 1 by linarith)
  apply (div_le_div_iff_of_pos_right hh).mpr
  exact_mod_cast (show a ≤ b by omega)

private theorem observed_row {n : ℕ} [NeZero n] (A : Fin n → Fin n → ℚ) (o k : Fin n) :
    let a := argmax fun i => A i o
    ((a,k), A a k) ∈ (demo A o 2).flatten := by
  dsimp only
  by_cases he : k = o
  · subst k
    apply List.mem_append_right
    simp [Paper01.Adaptive.run,ask,ids]
  · apply List.mem_append_left
    apply List.mem_map.mpr
    refine ⟨(_,k),?_,rfl⟩
    change (_,k) ∈ other (bestRow o (demo A o 1)) o
    rw [first_is]
    simp [other,he]

/-- On the grid of mesh 1/h, the two-line rule returns a pure saddle point
and its observed rational entry as the exact value when 4δ is below the mesh. -/
theorem grid_complete (n h : ℕ) [NeZero n] (hh : 0 < h)
    (δ : ℝ) (hδ : 0 ≤ δ) (hmesh : 4*δ < 1/(h:ℝ)) :
    ∃ (rule : Rule (Cell n) ℚ) (read : Hist n → Cell n × ℚ),
    ∀ A : Fin n → Fin n → ℚ,
      (∀ i j, ∃ k : ℕ, k ≤ h ∧ (A i j : ℝ) = (k : ℝ)/h) →
      (∃ B : Matrix (Fin n) (Fin n) ℝ, B.rank ≤ 1 ∧ ∀ i j, |(A i j:ℝ)-B i j| ≤ δ) →
      let t := Paper01.Adaptive.run rule (fun _ c => A c.1 c.2) 2
      let ((r,c),v) := read t
      queryCount t = 2*n-1 ∧ ((r,c),v) ∈ t.flatten ∧
        fullGap (fun i j => (A i j:ℝ)) (pureAction r) (pureAction c) = 0 ∧
        (v : ℝ) = gameValue (fun i j => (A i j:ℝ)) := by
  let o : Fin n := 0
  let read (t : Hist n) :=
    let s := decoder δ o t
    ((s.row,s.col), readEntry t (s.row,s.col))
  refine ⟨ask o,read,?_⟩
  intro A grid rank
  let t := demo A o 2
  let s := decoder δ o t
  let ar := fun i j => (A i j : ℝ)
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  have nonneg (i j) : 0 ≤ A i j := by
    obtain ⟨k,_,hk⟩ := grid i j
    have hr : 0 ≤ (A i j : ℝ) := by rw [hk]; positivity
    exact_mod_cast hr
  obtain ⟨hc,hl,hu,_,hw⟩ := run_certified A δ hδ o nonneg rank
  change (∀ j, s.lo ≤ A s.row j) at hl
  change (∀ i, ar i s.col ≤ s.hi) at hu
  change s.hi - s.lo ≤ 4*δ at hw
  have pairs (i j) : ar i s.col ≤ ar s.row j := by
    have hl' : (s.lo : ℝ) ≤ ar s.row j := Rat.cast_le.mpr (hl j)
    have hd : ar i s.col - ar s.row j < 1/(h:ℝ) := by linarith [hu i]
    obtain ⟨a,_,ha⟩ := grid i s.col
    obtain ⟨b,_,hb⟩ := grid s.row j
    dsimp only [ar] at hd ⊢
    rw [ha,hb] at hd ⊢
    exact grid_order hh' hd
  have hrow : s.row = argmax (fun i => A i o) := by
    change (decoder δ o (demo A o 2)).row = _
    rw [decoded]
    simp only [oracleResult]
    split_ifs <;> rfl
  have readval : readEntry t (s.row,s.col) = A s.row s.col := by
    rw [hrow]
    exact row_second A o s.col
  have seen : ((s.row,s.col),A s.row s.col) ∈ t.flatten := by
    rw [hrow]
    exact observed_row A o s.col
  have lb : lower ar (pureAction s.row) (ar s.row s.col) := by
    intro j
    rw [mean_action]
    exact pairs s.row j
  have ub : upper ar (pureAction s.col) (ar s.row s.col) := by
    intro i
    rw [mean_action]
    exact pairs i s.col
  obtain ⟨vl,vu⟩ := bounds_value lb ub
  change queryCount t = _ ∧ ((s.row,s.col), readEntry t (s.row,s.col)) ∈ _ ∧
    fullGap ar (pureAction s.row) (pureAction s.col) = 0 ∧
    (readEntry t (s.row,s.col) : ℝ) = gameValue ar
  rw [readval]
  refine ⟨hc,seen,?_,le_antisymm vl vu⟩
  unfold fullGap
  simp only [mean_action]
  have max_eq : Finset.univ.sup' Finset.univ_nonempty (fun i => ar i s.col) = ar s.row s.col :=
    le_antisymm (Finset.sup'_le _ _ fun i _ => pairs i s.col)
      (Finset.le_sup' (fun i => ar i s.col) (Finset.mem_univ s.row))
  have min_eq : Finset.univ.inf' Finset.univ_nonempty (ar s.row) = ar s.row s.col :=
    le_antisymm (Finset.inf'_le _ (Finset.mem_univ s.col))
      (Finset.le_inf' _ _ fun j _ => pairs s.row j)
  rw [max_eq, min_eq, sub_self]

end
end RankCheck.TwoLines
