import GapEndRead
import GapRationalSparseGeometry

/-! Pulling a certificate for the high endpoint back to the original
game exchanges the players and reverses the interval. -/
namespace Paper01.GapEndSymmetry
noncomputable section
open Upper.IntervalSolver GapRationalSparseGeometry

variable {I J : Type*} [Fintype I] [Fintype J]

def dual (A : I → J → ℝ) (j : J) (i : I) : ℝ := 1 - A i j

def swapState (b : State I J) : State J I :=
  ⟨1-b.hi,1-b.lo,b.col,b.row⟩

omit [Fintype I] [Fintype J] in
@[simp] theorem dual_dual (A : I → J → ℝ) : dual (dual A) = A := by
  funext i j
  dsimp [dual]
  ring

@[simp] theorem width_swap (b : State I J) : width (swapState b) = width b := by
  dsimp [width,swapState]
  ring

theorem midpoint_swap (b : State I J) : midpoint (swapState b) = 1-midpoint b := by
  dsimp [Upper.IntervalSolver.midpoint,swapState]
  ring

omit [Fintype I] [Fintype J] in
theorem dual_bounded {A : I → J → ℝ} (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1) :
    ∀ j i, dual A j i ∈ Set.Icc (0:ℝ) 1 := by
  intro j i
  constructor
  · exact sub_nonneg.mpr (hA i j).2
  · exact sub_le_self _ (hA i j).1

theorem sound_swap {A : I → J → ℝ} {b : State I J} (hb : sound A b) :
    sound (dual A) (swapState b) := by
  constructor
  · intro i
    change 1-b.hi ≤ mean b.col (fun j => 1-A i j)
    rw [mean_complement]
    exact sub_le_sub_left (hb.2 i) 1
  · intro j
    change mean b.row (fun i => 1-A i j) ≤ 1-b.lo
    rw [mean_complement]
    exact sub_le_sub_left (hb.1 j) 1

theorem sound_from_dual {A : I → J → ℝ} {b : State J I} (hb : sound (dual A) b) :
    sound A (swapState b) := by simpa only [dual_dual] using sound_swap hb

theorem value_dual [Nonempty I] [Nonempty J] (A : I → J → ℝ) :
    gameValue (dual A) = 1-gameValue A := by
  obtain ⟨x,y,hx,hy⟩ := saddle A
  let b : State I J := ⟨gameValue A,gameValue A,x,y⟩
  have hb : sound A b := ⟨hx,hy⟩
  have hs := sound_swap hb
  have hv := bounds_value hs.1 hs.2
  exact le_antisymm hv.2 hv.1

variable {n : ℕ} [NeZero n]

/-- The two loss matrices actually fed to the row-minimizing routine
are the transpose of the row-maximizing input, and its entrywise
complement, respectively. -/
theorem lower_readout (A : GapEnd.Board n) (h : GapEnd.Hist n) (ht : 0<h.length) :
    sound A (GapEndRead.state (GapEndRead.trans A) h ht) :=
  GapEndRead.valid (GapEndRead.trans A) h ht

theorem upper_readout (A : GapEnd.Board n) (h : GapEnd.Hist n) (ht : 0<h.length) :
    sound A (swapState (GapEndRead.state (fun i j => 1-A i j) h ht)) := by
  apply sound_from_dual
  exact GapEndRead.valid (fun i j => 1-A i j) h ht

#print axioms sound_from_dual
#print axioms value_dual
#print axioms upper_readout
end
end Paper01.GapEndSymmetry
