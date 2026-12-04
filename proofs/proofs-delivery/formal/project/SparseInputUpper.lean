import SparseUpper
import SparseInput
import RealPromise

/-! User-facing sparse upper bound on the original rational entry table.
The initial action is canonically fixed. No baseline values or decomposition
witness enter the algorithm, and the output and budget concern the same run. -/

namespace Paper01.Upper.SparseOuter

open Finset IntervalSolver StageBudget SparseCostScale
open scoped Classical
noncomputable section
variable {n d : ℕ}

def baselineCells (n d : ℕ) : Finset (SparseCost.Cell n) :=
  if 4*d+1 ≤ n then
    (univ ×ˢ SparseInput.cols n d) ∪ (SparseInput.rows n d ×ˢ univ) else ∅

theorem baselineCells_card (n d : ℕ) : (baselineCells n d).card ≤ n*(6*d+2) := by
  unfold baselineCells
  split_ifs with hk
  · exact Baseline.query_batch_cost _ _ (SparseInput.lines_card (by omega)) (SparseInput.lines_card hk)
  · simp

def originalTrial [Nonempty (Fin n)] (A : Baseline.Matrix n) (d : ℕ) (v ε : ℝ) : Trial n where
  output := SparseInput.stage A d v ε
  reads := (sparseTrial (baselineCells n d) (SparseInput.b A d) (SparseInput.c A d)
    (SparseInput.E A d) d v ε).reads

def initialStrategy (n : ℕ) [Nonempty (Fin n)] : Mix (Fin n) :=
  ⟨Pi.single (SparseInput.ref (n := n)) 1, single_mem_stdSimplex ℝ _⟩

/-- Accuracy on rational inputs with even arbitrary *real* hidden baseline
witnesses. The strategy and value estimate are computed by the deterministic
staged rule, and costs count its actual chronological batch sequence. -/
theorem original_upper [Nonempty (Fin n)] (A : Baseline.Matrix n) (d : ℕ)
    (promise : Baseline.RealSparse A d) (hd : 1 ≤ d) (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    let Ar := fun i j => (A i j : ℝ)
    let x := initialStrategy n
    let stage := originalTrial A d
    let N := stages s hs
    let out := stateAt x x stage N
    let qs := trace x x stage N
    fullGap Ar out.row out.col ≤ s ∧ |midpoint out - gameValue Ar| ≤ s/2 ∧
      (qs.length:ℝ) ≤ roundsBound s ∧ ((qs.map card).sum:ℝ) ≤ entriesBound n d s ∧
      (SparseCost.newCost ∅ qs:ℝ) ≤ min (n^2:ℝ) (entriesBound n d s) := by
  let Ar := fun i j => (A i j : ℝ)
  have hA (i j : Fin n) : Ar i j ∈ Set.Icc (0:ℝ) 1 := by
    change 0 ≤ (A i j : ℝ) ∧ (A i j : ℝ) ≤ 1
    exact_mod_cast promise.in_unit i j
  let x := initialStrategy n
  let stage := originalTrial A d
  apply compose Ar hA x x stage s hd hs hs1
  intro j _
  dsimp only [trialAt]
  rw [opening_error]
  let v := midpoint (stateAt x x stage j)
  let ε := tolerance j
  have hε : 0 < ε := div_pos (width_pos j) (by norm_num)
  have normal (fit : 4*d+1 ≤ n) : Nonempty (Baseline.Sparse A d) :=
    let ⟨r, _⟩ := promise.normalized (by omega) SparseInput.ref
    ⟨r⟩
  refine ⟨?_, trialLength _ _ _ _ d v j,
    trialEntries _ (baselineCells_card n d) _ _ _ hd v ε hε (fun fit => ?_)⟩
  · apply gives_of_correct
    change SparseRun.correct Ar v ε (SparseInput.stage A d v ε)
    by_cases fit : 4*d+1 ≤ n
    · exact SparseInput.stage_correct A d (Classical.choice (normal fit)) hd v ε hε
    · simpa only [SparseInput.stage, if_neg fit] using SparseRun.fullTest_correct Ar v ε hε.le
  · exact (SparseInput.decoded_facts A d (Classical.choice (normal fit)) fit).2.2

#print axioms original_upper
end
end Paper01.Upper.SparseOuter
