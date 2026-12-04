import SparseAlgorithm
import SparseOuter

/-! The complete multi-stage sparse solver on normalized matrix data.
The full sequence of requested batches is bundled with the returned strategies;
the preliminary baseline batch may be repeated in the specification and is
automatically deduplicated by the cumulative-cache cost. -/

namespace Paper01.Upper.SparseOuter

open Finset IntervalSolver StageBudget SparseCostScale SparseRun
open scoped Classical
noncomputable section
variable {n d : ℕ}

theorem gives_of_correct (A : Table n) (v ε : ℝ) (r : Raw n)
    (h : SparseRun.correct A v ε r) : gives A v ε r := by
  cases r <;> exact h

def sparseTrial [Nonempty (Fin n)] (baseCells : Finset (SparseCost.Cell n))
    (b c : Fin n → ℝ) (E : Table n) (d : ℕ) (v ε : ℝ) : Trial n where
  output := sparseStage b c E v ε d
  reads := if 4*d+1 ≤ n ∧ topCount d ε ≤ n then
    baseCells :: SparseCost.requests (runProblem b c E v ε d) (rounds ε)
  else [univ]

theorem trialLength [Nonempty (Fin n)] (baseCells : Finset (SparseCost.Cell n))
    (b c : Fin n → ℝ) (E : Table n) (d : ℕ) (v : ℝ) (j : ℕ) :
    (sparseTrial baseCells b c E d v (tolerance j)).reads.length ≤ trialBatches 2 2 4 j := by
  unfold sparseTrial
  split_ifs with h
  · simp [SparseCost.requests_length, rounds, trialBatches]
  · simp [trialBatches]; omega

theorem trialEntries [Nonempty (Fin n)] (baseCells : Finset (SparseCost.Cell n))
    (hbase : baseCells.card ≤ n*(6*d+2)) (b c : Fin n → ℝ) (E : Table n)
    (hd : 1 ≤ d) (v ε : ℝ) (hε : 0 < ε)
    (degree : 4*d+1 ≤ n → ∀ j, (univ.filter (fun i => E i j ≠ 0)).card ≤ d) :
    (((sparseTrial baseCells b c E d v ε).reads.map card).sum : ℝ) ≤ costEnvelope n d ε := by
  dsimp only [sparseTrial]
  have hb : (baseCells.card:ℝ) ≤ n*(6*(d:ℝ)+2) := by exact_mod_cast hbase
  by_cases fit : 4*d+1 ≤ n ∧ topCount d ε ≤ n
  · rw [if_pos fit]
    let p := runProblem b c E v ε d
    let M := topCount d ε
    let T := rounds ε
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    have hp : 0 < (M : ℝ) := (by positivity : (0 : ℝ) < 2*d/ε).trans_le (Nat.le_ceil _)
    have hM : 0 < M := by exact_mod_cast hp
    have ht := topChoice_ok b M hM fit.2
    have hi : (p.run 0).rows.card ≤ M := ht.2.2.2.le
    have hτ : 0 < p.τ := by change 0 < ε/(4*(d:ℝ)); positivity
    have raw := SparseCost.raw_trial p d M T hτ (degree fit.1) hi
    have fail : ¬(n < 4*d+1 ∨ n < topCount d ε) := by omega
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, costEnvelope, if_neg fail]
    have cap : (n:ℝ)*M + T*((n:ℝ)*(1+d)/p.τ) = stageQueries n d ε := by
      change (n:ℝ)*M + T*((n:ℝ)*(1+d)/threshold d ε) = n*(M + (T:ℝ)*(1+d)/threshold d ε)
      ring
    exact add_le_add hb (raw.trans_eq cap)
  · rw [if_neg fit]
    have fail : n < 4*d+1 ∨ n < topCount d ε := by omega
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, costEnvelope, if_pos fail]
    nlinarith [show 0 ≤ (n:ℝ)*(6*(d:ℝ)+2) by positivity]

/-- The actual decisions, realized matrix payoffs, ordered batches, raw
query count, and cumulative cache all occur in one statement. -/
theorem sparse_upper [Nonempty (Fin n)] (baseCells : Finset (SparseCost.Cell n))
    (hbase : baseCells.card ≤ n*(6*d+2)) (b c : Fin n → ℝ) (E : Table n)
    (unit : ∀ i j, b i+c j+E i j ∈ Set.Icc (0:ℝ) 1)
    (amplitude : 4*d+1 ≤ n → ∀ i j, |E i j| ≤ 2)
    (rowDeg : ∀ i, (SparsePayoff.support (E i)).card ≤ d)
    (colDeg : ∀ j, (univ.filter (fun i => E i j ≠ 0)).card ≤ d)
    (x y : Mix (Fin n)) (s : ℝ) (hd : 1 ≤ d) (hs : 0 < s) (hs1 : s < 1) :
    let A := fun i j => b i+c j+E i j
    let stage := sparseTrial baseCells b c E d
    let N := stages s hs
    let out := stateAt x y stage N
    let qs := trace x y stage N
    fullGap A out.row out.col ≤ s ∧ |midpoint out - gameValue A| ≤ s/2 ∧
      (qs.length:ℝ) ≤ roundsBound s ∧ ((qs.map card).sum:ℝ) ≤ entriesBound n d s ∧
      (SparseCost.newCost ∅ qs:ℝ) ≤ min (n^2:ℝ) (entriesBound n d s) := by
  apply compose _ unit x y _ s hd hs hs1
  intro j _
  dsimp only [trialAt]
  rw [opening_error]
  let v := midpoint (stateAt x y (sparseTrial baseCells b c E d) j)
  let ε := tolerance j
  have hε : 0 < ε := div_pos (width_pos j) (by norm_num)
  refine ⟨?_, trialLength baseCells b c E d v j, trialEntries baseCells hbase b c E hd v ε hε (fun _ => colDeg)⟩
  apply gives_of_correct
  change SparseRun.correct _ v ε (sparseStage b c E v ε d)
  by_cases fits : 4*d+1 ≤ n
  · exact sparseStage_correct b c E v ε d hd hε (amplitude fits) rowDeg colDeg
  · simpa only [sparseStage, fits, false_and, if_false] using
      fullTest_correct (fun i j => b i+c j+E i j) v ε hε.le

#print axioms sparse_upper
end
end Paper01.Upper.SparseOuter
