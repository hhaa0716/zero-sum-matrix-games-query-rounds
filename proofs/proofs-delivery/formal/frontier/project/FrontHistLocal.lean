import FrontTwoBatch
import FrontLocalGame
import ZeroErrorSampling

/-! Exact data visible to an individual trial inside a parallel batch.
A trial ignores any additional cells queried by other trials. -/
namespace Paper01.FrontHistLocal

open BinaryReduction.FrontTwoBatch
open Upper.IntervalSolver Upper.ZeroError
noncomputable section
variable {n d l g k : ℕ}

def mat (A : Board n) (i j : Fin n) : ℝ := (A (i,j) : ℝ)

def surrogate (p : Probe n d l) (A : Board n) : Fin n → Fin n → ℝ :=
  FrontLocalGame.masked (mat A) (Set.range p.smallRows) (Set.range p.largeRows)
    (Set.range p.smallCols) (Set.range p.largeCols)

theorem surrogate_read (P : Fin g → Probe n d l) (a : Fin g) (A : Board n) :
    surrogate (P a) (masked (firstCells P) A) = surrogate (P a) A := by
  apply FrontLocalGame.masked_eq_of_agree
  intro i j h
  change ((masked (firstCells P) A (i,j) : ℚ) : ℝ) = (A (i,j) : ℝ)
  apply congrArg Rat.cast
  apply masked_mem
  rcases h with ⟨u,rfl⟩ | ⟨v,rfl⟩ | ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩
  · exact first_row P a u j
  · exact first_col P a i v
  · exact first_rect P a u v

def saddle (p : Probe n d l) (M : Fin n → Fin n → ℝ) (bs bl : ℝ)
    (hd : 0<d) (hs : 0≤bs) (hl : 0≤bl) :=
  FrontLocalGame.solve M (Set.range p.smallRows) (Set.range p.largeRows)
    (Set.range p.smallCols) (Set.range p.largeCols) bs bl
    ⟨_, ⟨⟨0,hd⟩,rfl⟩⟩ ⟨_, ⟨⟨0,hd⟩,rfl⟩⟩ hs hl

def strategies (p : Probe n d l) (M : Fin n → Fin n → ℝ) (bs bl : ℝ)
    (hd : 0<d) (hs : 0≤bs) (hl : 0≤bl) : Mix (Fin n) × Mix (Fin n) :=
  let w := saddle p M bs bl hd hs hl
  (⟨w.x, w.hx.1⟩, ⟨w.y, w.hy.1⟩)

def rowScores (e : Emp n k) (A : Board n) (i : Fin n) : ℝ :=
  SamplingNet.empirical (mat A i) e.cols

def colScores (e : Emp n k) (A : Board n) (j : Fin n) : ℝ :=
  SamplingNet.empirical (fun i => mat A i j) e.rows

theorem rowScores_read (E : Fin g → Emp n k) (a : Fin g) (A : Board n) :
    rowScores (E a) (masked (secondCells E) A) = rowScores (E a) A := by
  funext i
  unfold rowScores SamplingNet.empirical mat
  simp only [masked_mem (second_col E a i _)]

theorem colScores_read (E : Fin g → Emp n k) (a : Fin g) (A : Board n) :
    colScores (E a) (masked (secondCells E) A) = colScores (E a) A := by
  funext j
  unfold colScores SamplingNet.empirical mat
  simp only [masked_mem (second_row E a _ j)]

theorem rowScores_exact (hk : 0<k) (e : Emp n k) (A : Board n) (i : Fin n) :
    rowScores e A i = mean (empiricalMix hk e.cols) (mat A i) := (empirical_mean ..).symm

theorem colScores_exact (hk : 0<k) (e : Emp n k) (A : Board n) (j : Fin n) :
    colScores e A j = mean (empiricalMix hk e.rows) (fun i => mat A i j) :=
  (empirical_mean ..).symm

end
end Paper01.FrontHistLocal
