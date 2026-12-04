import DenseBasicTrace
import DenseExplicit
import DenseTrialPaths

/-! Join the sampled path, its decision and its observed entries for the same
algorithm. Thresholds may depend arbitrarily on earlier replies. -/
namespace Paper01.Upper.DensePathCost
open DenseBasicSchedule DenseBasicTrace StageBudget DenseTrialPaths DenseTrialOutcome Finset
noncomputable section

variable {n : ℕ} [NeZero n] {ξ : ℝ}

abbrev StagePath (n : ℕ) (ξ : ℝ) (j : ℕ) :=
  Path n (DenseExplicit.rows n ξ j) (DenseExplicit.columns n ξ j) (DenseExplicit.empirical n ξ j)
    (innerSteps (tolerance j) (1/4))

def execPath (A : DenseStage.Matrix n) (j : ℕ) (v : ℝ) (p : StagePath n ξ j) :=
  let h := TrialPaths.leaf DensePrefix.write 0
    (base n (DenseExplicit.columns n ξ j) (DenseExplicit.empirical n ξ j)) p.2
  execute A p.1 h v (delta j) (potentialDepth n) (innerSteps (tolerance j) (1/4))

theorem path_spec (A : DenseStage.Matrix n) (j : ℕ) (v : ℝ) (p : StagePath n ξ j) :
    let r := execPath A j v p
    r.1 = pathReply A v (tolerance j) (1/4) p ∧
      r.2.length ≤ 1+3*steps j ∧ spent r.2 ≤ entrySlots n ξ j := by
  have round_eq : innerSteps (tolerance j) (1/4) = steps j := by
    simp only [innerSteps, steps, show 2*(8/(1/4:ℝ)) = 64 by norm_num]
  let h := TrialPaths.leaf DensePrefix.write 0
    (base n (DenseExplicit.columns n ξ j) (DenseExplicit.empirical n ξ j)) p.2
  have s := execute_spec A p.1 h v (delta j) (potentialDepth n) (innerSteps (tolerance j) (1/4))
  refine ⟨s.1,?_,?_⟩
  · exact s.2.1.trans_eq (by rw [round_eq])
  · exact s.2.2.trans_eq (by
      simp only [round_eq,entrySlots,lineSlots,DenseExplicit.rows,DenseExplicit.columns,
        DenseExplicit.empirical])

theorem all_path_cost (s : ℝ) (hs : 0<s) (ξ : ℝ) (A : DenseStage.Matrix n)
    (v : ℕ → ℝ) (p : ∀ j, StagePath n ξ j) :
    let reads := fun j => (execPath A j (v j) (p j)).2
    (∑ j ∈ range (stages s hs), spent (reads j)) ≤ queries s hs n ξ ∧
      (∑ j ∈ range (stages s hs), (reads j).length) ≤ batches s hs := by
  let h (j : ℕ) := path_spec A j (v j) (p j)
  exact ⟨sum_le_sum (fun j _ => (h j).2.2),sum_le_sum (fun j _ => (h j).2.1)⟩

#print axioms path_spec
#print axioms all_path_cost
end
end Paper01.Upper.DensePathCost
