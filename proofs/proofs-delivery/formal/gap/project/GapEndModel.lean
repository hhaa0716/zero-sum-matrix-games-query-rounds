import GapEndResultMeas
import SparseMatching
import CostPadding

/-! Endpoint solver in the original per-input private-coin model. One
public final padding batch makes the billed query count constant without
changing the decoder or its joint success event. -/
namespace Paper01.GapEndModel
open MeasureTheory Adaptive ValueQueryModel GapEndLaw GapEndRates GapEndResult
open BinaryReduction.FrontTwoBatch Upper.IntervalSolver
noncomputable section
variable {n : ℕ} [NeZero n]

def rounds (n : ℕ) (d : ℝ) := 2*phases (Real.log n) d

def budget (n : ℕ) (d : ℝ) := min (n^2)
  ((phases (Real.log n) d)*(2*n*pool (Real.log n)+2*n*block (Real.log n)))

def askP (n : ℕ) [NeZero n] (d : ℝ) (u : Tape n d) : Rule (Cell n) ℚ :=
  Upper.CostPadding.paddedRule (0,0) (rounds n d) (budget n d) (ask (rule n u))

def outP (n : ℕ) [NeZero n] (d : ℝ) (u : Tape n d) :=
  Upper.CostPadding.paddedOut (decoder n u)

def board (A : MatrixInput n) : Board n := fun p => A p.1 p.2

theorem bounds (n : ℕ) (d : ℝ) (hx : 200000 ≤ Real.log n) (hy : 1 ≤ Real.log (Real.log n))
    (hd : 1 ≤ d) (hmax : d ≤ radius n) :
    ((rounds n d+1:ℕ):ℝ) ≤ 6002*d*Real.log n/Real.log (Real.log n)+1 ∧
    (budget n d:ℝ) ≤ 80000*(n:ℝ)*d*(Real.log n)^2*Real.sqrt (Real.log n) := by
  obtain ⟨hb,hq⟩ := GapEndBudget.parametric n (Real.log n) d hx hy hd hmax
  have q : budget n d ≤ (phases (Real.log n) d)*(2*n*pool (Real.log n)+2*n*block (Real.log n)) :=
    min_le_right _ _
  constructor
  · simp only [rounds,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    linarith only [hb]
  · exact (Nat.cast_le.mpr q).trans hq

theorem paid (A : MatrixInput n) (d : ℝ) (u : Tape n d) :
    queryCount (observe (askP n d) (rounds n d+1) A u) = budget n d := by
  apply Upper.CostPadding.exact_cost
  exact (GapEndDualPaid.actual (board A) (t d) (steps (Real.log n) d) (block (Real.log n))
    (phases (Real.log n) d) u).2.1

theorem output (A : MatrixInput n) (d : ℝ) (u : Tape n d) :
    outP n d u (observe (askP n d) (rounds n d+1) A u) =
      decoder n u (record (board A) u) :=
  Upper.CostPadding.padded_output (0,0) (rounds n d) (budget n d)
    (ask (rule n u)) (fun _ => board A) (decoder n u)

/-- The same public rule, decoder and tape law work for all promised
inputs. The two output claims are tested on one and the same run. -/
theorem performance (A : MatrixInput n) (d : ℝ) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℚ) 1)
    (hx : 200000 ≤ Real.log n) (hy : 1 ≤ Real.log (Real.log n))
    (hd : 1 ≤ d) (hmax : d ≤ radius n)
    (hv : min (gameValue (fun i j => (A i j:ℝ))) (1-gameValue (fun i j => (A i j:ℝ)))
      ≤ d/Real.log n) :
    Upper.SparseMatching.Performance (law n d) (askP n d) (rounds n d+1) A (budget n d)
      {u | let out := outP n d u (observe (askP n d) (rounds n d+1) A u)
           fullGap (fun i j => (A i j:ℝ)) out.row out.col ≤ 1/Real.log n ∧
             |midpoint out - gameValue (fun i j => (A i j:ℝ))| ≤ (1/Real.log n)/2} := by
  let _ : IsProbabilityMeasure (law n d) := GapEndResult.probability d
  have cost := Upper.CostPadding.tape_cost (law n d) (0,0) (rounds n d) (budget n d)
    (fun (u : Tape n d) => ask (rule n u)) (fun _ => board A)
    (fun u => (GapEndDualPaid.actual (board A) (t d) (steps (Real.log n) d)
      (block (Real.log n)) (phases (Real.log n) d) u).2.1)
  have bd (i j : Fin n) : GapEndImplemented.raw (board A) i j ∈ Set.Icc (0:ℝ) 1 := by
    change 0 ≤ (A i j:ℝ) ∧ (A i j:ℝ) ≤ 1
    exact ⟨by exact_mod_cast (hA i j).1,by exact_mod_cast (hA i j).2⟩
  have win := GapEndResult.successExactAt (board A) bd hx hy hd hmax hv
  refine ⟨cost.1,cost.2.1,cost.2.2.le,?_,?_⟩
  · simp only [output]
    change MeasurableSet {u : Tape n d | let out := decoder n u (record (board A) u)
      fullGap (GapEndImplemented.raw (board A)) out.row out.col ≤ 1/Real.log n ∧
        |midpoint out-gameValue (GapEndImplemented.raw (board A))| ≤ (1/Real.log n)/2}
    exact win.1
  · simp only [output]
    exact (by norm_num : (2/3:ℝ) ≤ 5/6).trans win.2

#print axioms paid
#print axioms bounds
#print axioms performance
end
end Paper01.GapEndModel
