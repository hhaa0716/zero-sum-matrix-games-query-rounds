import DegreeOneCounting
import OutputMatch
import Mathlib.LinearAlgebra.Matrix.Rank

/-! One batch on binary matrices of real rank at most one.
The one-batch transcript and private-coin averaging lemmas are reused. -/
namespace RankCheck.OneBatch
open MeasureTheory HiddenPath HiddenPath.Search Paper01 Paper01.Upper
open Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel
open Paper01.Upper.DegreeOneCounting
open scoped Classical

def board {n : ℕ} (b : Bool) (i j : Fin n) : MatrixInput n := fun r c =>
  (if r = i then 1 else 0) * (if b = true ∧ c = j then 0 else 1)

def asReal {n : ℕ} (A : MatrixInput n) : Matrix (Fin n) (Fin n) ℝ := fun r c => (A r c : ℝ)

def promised {n : ℕ} (A : MatrixInput n) : Prop :=
  (∀ r c, A r c = 0 ∨ A r c = 1) ∧ (asReal A).rank ≤ 1

theorem allowed {n : ℕ} (b : Bool) (i j : Fin n) : promised (board b i j) := by
  constructor
  · intro r c
    by_cases h : r=i <;> by_cases h' : b=true ∧ c=j <;> simp [board,h,h']
  · let x : Fin n → ℝ := fun r => if r=i then 1 else 0
    let y : Fin n → ℝ := fun c => if b=true ∧ c=j then 0 else 1
    have he : asReal (board b i j) = Matrix.vecMulVec x y := by
      ext r c
      by_cases h : r=i <;> by_cases h' : b=true ∧ c=j <;> simp [asReal,board,Matrix.vecMulVec,x,y,h,h']
    rw [he]
    exact Matrix.rank_vecMulVec_le x y

theorem cert {n : ℕ} (b : Bool) (i j : Fin n) :
    HasValue (board b i j) (if b then 0 else 1) := by
  refine ⟨point i,point j,?_,?_⟩
  · intro c
    rw [payoff_point]
    by_cases hc : c=j <;> cases b <;> norm_num [board,hc]
  · intro r
    rw [payoff_point]
    by_cases hr : r=i <;> cases b <;> norm_num [board,hr]

theorem value {n : ℕ} (b : Bool) (i j : Fin n) :
    IntervalSolver.gameValue (asReal (board b i j)) = (if b then 0 else 1) := by
  change IntervalSolver.gameValue (fun r c => (board b i j r c : ℝ)) = _
  rw [OutputMatch.certified_value (cert b i j)]
  cases b <;> norm_num

theorem absent {Ω : Type*} {n : ℕ} (ask : Ω → Rule (Cell n) ℚ)
    {rounds : ℕ} (hr : rounds ≤ 1) (w : Ω) (p : Cell n) (missed : p ∉ positions ask rounds w) :
    observe ask rounds (board true p.1 p.2) w = observe ask rounds (board false p.1 p.2) w := by
  apply miss_eq ask hr w
  intro x hx
  by_cases h : x.1 = p.1
  · have h' : x.2 ≠ p.2 := fun e => missed ((Prod.ext h e) ▸ hx)
    simp [board,h,h']
  · simp [board,h]

/-- No distribution on the private tape and no prior on the input is fixed.
The guarantee and all cost/measurability hypotheses are exactly the paper's
performance record, restricted to the promised matrices. -/
theorem lower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) [NeZero n] (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → ℝ)
    (rounds : ℕ) (hr : rounds ≤ 1) (ε q : ℝ) (hε : ε < 1/2)
    (perf : ∀ A : MatrixInput n, promised A → SparseMatching.Performance μ ask rounds A q
      {w | |out w (observe ask rounds A w) - IntervalSolver.gameValue (asReal A)| ≤ ε}) :
    (n:ℝ)^2/3 ≤ q := by
  classical
  let A (u : Bool × Cell n) := board u.1 u.2.1 u.2.2
  let event (u : Bool × Cell n) : Set Ω := {w | |out w (observe ask rounds (A u) w) -
    IntervalSolver.gameValue (asReal (A u))| ≤ ε}
  have perf' (u : Bool × Cell n) : SparseMatching.Performance μ ask rounds (A u) q (event u) :=
    perf (A u) (allowed u.1 u.2.1 u.2.2)
  let cost (w : Ω) : ℝ := (positions ask rounds w).length
  have ce (u : Bool × Cell n) :
      (fun w => (queryCount (observe ask rounds (A u) w):ℝ)) = cost := by
    funext w
    simp [cost,cost_eq ask hr]
  let base : Bool × Cell n := (false,0,0)
  have h := average μ event (fun u => (perf' u).mwin) (fun u => (perf' u).win)
    cost (ce base ▸ (perf' base).icost) (ce base ▸ (perf' base).cost) (base := (n:ℝ)^2) (by
      intro w
      apply value_count _ (fun u => w ∈ event u)
      intro z hz goodS goodW
      change |out w (observe ask rounds (board false z.1 z.2) w) - _| ≤ ε at goodS
      change |out w (observe ask rounds (board true z.1 z.2) w) - _| ≤ ε at goodW
      dsimp [A] at goodS goodW
      rw [value] at goodS goodW
      rw [absent ask hr w z hz] at goodW
      simp at goodS goodW
      linarith [(abs_le.mp goodS).1,(abs_le.mp goodW).2])
  simp [Fintype.card_prod,pow_two] at h ⊢
  nlinarith
theorem base_independent {n : ℕ} (i j k : Fin n) : board false i j = board false i k := by
  funext r c
  simp [board]

theorem heavy {n : ℕ} [NeZero n] (i j : Fin n)
    (x y : IntervalSolver.Mix (Fin n)) (s : ℝ)
    (good : IntervalSolver.fullGap (asReal (board true i j)) x y ≤ s) : 1-s ≤ y.val j := by
  classical
  let A := asReal (board true i j)
  have entry (c : Fin n) : A i c = 1 - (if c=j then 1 else 0) := by
    by_cases hc : c=j <;> simp [A,asReal,board,hc]
  have er : IntervalSolver.mean y (A i) = 1 - y.val j := by
    simp only [IntervalSolver.mean,entry,mul_sub,Finset.sum_sub_distrib,mul_one,y.property.2]
    simp [mul_ite]
  have ec : IntervalSolver.mean x (fun r => A r j) = 0 := by
    have ez (r : Fin n) : A r j = 0 := by simp [A,asReal,board]
    simp [IntervalSolver.mean,ez]
  have high := Finset.le_sup' (s := Finset.univ) (f := fun r => IntervalSolver.mean y (A r))
    (Finset.mem_univ i)
  have low := Finset.inf'_le (s := Finset.univ)
    (f := fun c => IntervalSolver.mean x (fun r => A r c)) (Finset.mem_univ j)
  rw [er] at high
  rw [ec] at low
  change Finset.univ.sup' _ (fun r => IntervalSolver.mean y (A r)) -
    Finset.univ.inf' _ (fun c => IntervalSolver.mean x (fun r => A r c)) ≤ s at good
  linarith

/-- Strategy search alone on the same binary rank-one promise. -/
theorem strategy_lower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) [NeZero n] (ask : Ω → Rule (Cell n) ℚ)
    (row col : Ω → Transcript (Cell n) ℚ → IntervalSolver.Mix (Fin n))
    (rounds : ℕ) (hr : rounds ≤ 1) (s q : ℝ) (hs : s<1)
    (perf : ∀ A : MatrixInput n, promised A → SparseMatching.Performance μ ask rounds A q
      {w | IntervalSolver.fullGap (asReal A)
        (row w (observe ask rounds A w)) (col w (observe ask rounds A w)) ≤ s}) :
    (2/3:ℝ)*(n:ℝ)^2 ≤ (n:ℝ)/(1-s) + q := by
  classical
  let A (z : Cell n) := board true z.1 z.2
  let event (z : Cell n) : Set Ω := {w | IntervalSolver.fullGap (asReal (A z))
    (row w (observe ask rounds (A z) w)) (col w (observe ask rounds (A z) w)) ≤ s}
  have pf (z : Cell n) : SparseMatching.Performance μ ask rounds (A z) q (event z) :=
    perf (A z) (allowed true z.1 z.2)
  let cost (w : Ω) : ℝ := (positions ask rounds w).length
  have ce (z : Cell n) : (fun w => (queryCount (observe ask rounds (A z) w):ℝ)) = cost := by
    funext w; simp [cost,cost_eq ask hr]
  let base : Cell n := (0,0)
  have h := average μ event (fun z => (pf z).mwin) (fun z => (pf z).win)
    cost (ce base ▸ (pf base).icost) (ce base ▸ (pf base).cost) (base := (n:ℝ)/(1-s)) (by
      intro w
      apply search_count _ (fun z => w ∈ event z)
        (fun i => OutputMatch.lowerModelStrategy (col w (observe ask rounds (board false i 0) w)))
        (by linarith)
      intro z hz good
      have g := heavy z.1 z.2 _ _ s good
      change _ ≤ (col w (observe ask rounds (board true z.1 z.2) w)).val z.2 at g
      rw [absent ask hr w z hz,base_independent z.1 z.2 0] at g
      exact g)
  simpa [Fintype.card_prod,pow_two] using h
end RankCheck.OneBatch
