import GapCutLocal
import FrontHistLocal

/-! A flattened probe retains the label of every draw, including duplicates.
The slot map assigns each supplementary draw to one of the H higher layers.
Taking cumulative supports gives exactly the mass polytopes of the local game. -/
namespace Paper01.GapExecSolver
open BinaryReduction.FrontTwoBatch FrontHistLocal Upper.IntervalSolver
noncomputable section
variable {n d l H : ℕ}

def cumulative (tier : Fin l → Fin H) (s : Fin d → Fin n) (w : Fin l → Fin n)
    (j : Fin (H+1)) : Set (Fin n) :=
  Set.range s ∪ {i | ∃ a, (tier a).val < j.val ∧ w a = i}

theorem prefix_mono (tier : Fin l → Fin H) (s : Fin d → Fin n) (w : Fin l → Fin n) :
    Monotone (cumulative tier s w) := by
  intro j j' jj i h
  rcases h with h | ⟨a,ha,rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨a,lt_of_lt_of_le ha jj,rfl⟩

@[simp] theorem prefix_zero (tier : Fin l → Fin H) (s : Fin d → Fin n) (w : Fin l → Fin n) :
    cumulative tier s w 0 = Set.range s := by ext i; simp [cumulative]

@[simp] theorem prefix_last (tier : Fin l → Fin H) (s : Fin d → Fin n) (w : Fin l → Fin n) :
    cumulative tier s w (Fin.last H) = Set.range s ∪ Set.range w := by
  ext i
  constructor
  · rintro (h | ⟨a,_,ha⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a,ha⟩
  · rintro (h | ⟨a,ha⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a,(tier a).isLt,ha⟩

private theorem small_ne (tier : Fin l → Fin H) (s : Fin d → Fin n) (w : Fin l → Fin n)
    (hd : 0<d) : (cumulative tier s w 0).Nonempty := ⟨s ⟨0,hd⟩,Or.inl ⟨_,rfl⟩⟩

def localSolve (tier : Fin l → Fin H) (b : Fin (H+1) → ℝ) (hd : 0<d) (hb : ∀ j, 0≤b j)
    (p : Probe n d l) (M : Fin n → Fin n → ℝ) :=
  GapCutLocal.solve M (cumulative tier p.smallRows p.largeRows) (cumulative tier p.smallCols p.largeCols)
    b (prefix_mono ..) (prefix_mono ..) (small_ne _ _ _ hd) (small_ne _ _ _ hd) hb

def strategies (tier : Fin l → Fin H) (b : Fin (H+1) → ℝ) (hd : 0<d) (hb : ∀ j, 0≤b j)
    (p : Probe n d l) (M : Fin n → Fin n → ℝ) : Mix (Fin n) × Mix (Fin n) :=
  let o := localSolve tier b hd hb p M
  (⟨o.x,o.hx.1⟩, ⟨o.y,o.hy.1⟩)

def stage (tier : Fin l → Fin H) (b : Fin (H+1) → ℝ) (hd : 0<d) (hb : ∀ j, 0≤b j)
    (p : Probe n d l) (A : Board n) (unit : ∀ i j, mat A i j ∈ Set.Icc 0 1) :
    GapCut.Stage (mat A) (b 0) (b (Fin.last H)) := by
  apply GapCutLocal.stage (mat A) (surrogate p A)
    (cumulative tier p.smallRows p.largeRows) (cumulative tier p.smallCols p.largeCols) b
    (prefix_mono ..) (prefix_mono ..) (small_ne _ _ _ hd) (small_ne _ _ _ hd) hb
    (fun i j => FrontLocalGame.masked_range unit (Set.range p.smallRows) (Set.range p.largeRows)
      (Set.range p.smallCols) (Set.range p.largeCols) i j)
  intro i j vis
  apply FrontLocalGame.masked_agrees
  simp only [prefix_zero,prefix_last,FrontBlind.visible,Set.mem_union] at vis ⊢
  tauto

theorem stage_moves (tier : Fin l → Fin H) (b : Fin (H+1) → ℝ) (hd : 0<d) (hb : ∀ j, 0≤b j)
    (p : Probe n d l) (A : Board n) (unit : ∀ i j, mat A i j ∈ Set.Icc 0 1) :
    let xy := strategies tier b hd hb p (surrogate p A)
    (stage tier b hd hb p A unit).x = xy.1.val ∧ (stage tier b hd hb p A unit).y = xy.2.val :=
  ⟨rfl,rfl⟩

#print axioms stage_moves
end
end Paper01.GapExecSolver
