import OutputMatch
import RealPromise

/-! Hard inputs for the one-batch lower bounds at degree one. The enabled
board lowers one hidden cell of an otherwise constant high row. -/
namespace Paper01.Upper.DegreeOneHard
open Finset HiddenPath HiddenPath.Search

def matrix {n : ℕ} (b : Bool) (i j : Fin n) : Baseline.Matrix n :=
  fun r c => if r = i then (if b = true ∧ c = j then 1/2 else 1) else 1/2

noncomputable def target (b : Bool) : ℝ := if b then 1/2 else 1

theorem off {n : ℕ} (i j r c : Fin n) (h : (r,c) ≠ (i,j)) :
    matrix true i j r c = matrix false i j r c := by
  by_cases hr : r = i
  · have hc : c ≠ j := fun e => h (Prod.ext hr e)
    simp [matrix,hr,hc]
  · simp [matrix,hr]

theorem base_independent {n : ℕ} (i j j' : Fin n) : matrix false i j = matrix false i j' := by
  funext r c; simp [matrix]

noncomputable def promise {n : ℕ} (b : Bool) (i j : Fin n) : Baseline.RealSparse (matrix b i j) 1 where
  b r := if r = i then 1 else 1/2
  c _ := 0
  E r c := if b = true ∧ r = i ∧ c = j then -(1/2) else 0
  entry r c := by
    by_cases hr : r = i <;> by_cases hc : c = j <;> cases b <;> norm_num [matrix,hr,hc]
  in_unit r c := by
    by_cases hr : r = i <;> by_cases hc : c = j <;> cases b <;> norm_num [matrix,hr,hc]
  row_degree r := by
    apply le_trans (Finset.card_le_card (t := {j}) ?_) (by simp)
    intro c hc
    by_contra hne
    exact (mem_filter.mp hc).2 (by simp_all)
  col_degree c := by
    apply le_trans (Finset.card_le_card (t := {i}) ?_) (by simp)
    intro r hr
    by_contra hne
    exact (mem_filter.mp hr).2 (by simp_all)

/-- Both bit values have a rational pure saddle at the hidden row and column. -/
theorem certificate {n : ℕ} (b : Bool) (i j : Fin n) :
    HasValue (matrix b i j) (if b then 1/2 else 1) := by
  refine ⟨point i,point j,?_,?_⟩
  · intro c
    rw [payoff_point]
    by_cases hc : c = j <;> cases b <;> norm_num [matrix,hc]
  · intro r
    rw [payoff_point]
    by_cases hr : r = i <;> cases b <;> norm_num [matrix,hr]

theorem value {n : ℕ} (b : Bool) (i j : Fin n) :
    IntervalSolver.gameValue (fun r c => (matrix b i j r c : ℝ)) = target b := by
  rw [OutputMatch.certified_value (certificate b i j)]
  cases b <;> norm_num [target]

/-- Against the hidden pure column every row earns one half, whereas the
hidden pure row earns one minus half the mass on that column. The two
ordinary deviation inequalities force the stated mass. -/
theorem heavy {n : ℕ} (i j : Fin n) (x y : Mixed (Fin n)) (s : ℝ)
    (hn : OrdinaryNash (fun r c => (matrix true i j r c : ℝ)) x y s) :
    1 - 4*s ≤ y.weight j := by
  have entryCol (r : Fin n) : (matrix true i j r j : ℝ) = 1/2 := by
    by_cases hr : r = i <;> norm_num [matrix,hr]
  have entryRow (c : Fin n) : (matrix true i j i c : ℝ) = 1 - (if c = j then 1/2 else 0) := by
    by_cases hc : c = j <;> norm_num [matrix,hc]
  obtain ⟨hr,hc⟩ := hn
  specialize hr i
  specialize hc j
  change mean y (fun c => (matrix true i j i c : ℝ)) ≤ _ at hr
  change _ ≤ mean x (fun r => (matrix true i j r j : ℝ)) at hc
  simp only [entryCol,mean_const] at hc
  have row : mean y (fun c => (matrix true i j i c : ℝ)) = 1 - y.weight j / 2 := by
    simp [mean,entryRow,mul_sub,mul_ite,sum_sub_distrib,y.total]
    ring
  rw [row] at hr
  linarith

#print axioms promise
#print axioms value
#print axioms heavy
end Paper01.Upper.DegreeOneHard
