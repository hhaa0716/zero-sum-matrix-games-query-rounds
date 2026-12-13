import Batch2Tree
import Batch2Realize

namespace Batch2.Run
open Lot BinaryReduction.FrontTwoBatch
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
noncomputable section
variable {G : Type} {n T B K t j : ℕ} [NeZero n]
variable {A : G → Board n} {a c : G} {x y : Raw n T}

def vec (A : Board n) (x : Raw n T) (s : Bool) (t : ℕ) (i : Fin n) : ℝ :=
  let l := line (!s) A (pick (!s) (step x t)).1
  if s then 1-l i else l i

theorem vec_known (e : view A B K t a x = view A B K t c y)
    (hj : j < t) {s : Bool} (hs : seen B K t x j (!s)) :
    vec (A a) x s j = vec (A c) y s j := by
  obtain ⟨f,g⟩ := view_iff.mp e
  funext i
  dsimp only [vec]
  rw [g j hj (!s) hs,step_known f hj]

theorem vec_unit {A : Board n} (h : ∀ z, A z ∈ Set.Icc (0:ℚ) 1) (x : Raw n T)
    (s : Bool) (t : ℕ) (i : Fin n) : vec A x s t i ∈ Set.Icc (0:ℝ) 1 := by
  have u (z : Cell n) : (A z:ℝ) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by exact_mod_cast (h z).1,by exact_mod_cast (h z).2⟩
  cases s
  · exact u _
  · have b := u ((step x t).1.1,i)
    change 1-(A ((step x t).1.1,i):ℝ) ∈ Set.Icc (0:ℝ) 1
    constructor <;> linarith [b.1,b.2]

variable [NeZero T]
def winner (A : Board n) (x : Raw n T) (s : Bool) :=
  restricted (fun i : Fin T => vec A x s i)

def benchmark (A : G → Board n) : Comparator G n T :=
  fun s a x => (winner (A a) x s).p

def result (A : Board n) (x : Raw n T) : Answer n :=
  Batch2.decode (fun t : Fin T => (step x t).1.1) (fun t : Fin T => (step x t).2.1)
    (fun t : Fin T => vec A x false t) (fun t : Fin T => vec A x true t)

theorem result_eq (B K : ℕ) (hB : 0 < B) (hK : 0 < K)
    (e : view A B K T a x = view A B K T c y) :
    result (A a) x = result (A c) y := by
  have same := (view_iff.mp e).1
  rw [trim_full,trim_full] at same
  subst y
  have b : cut B K T x = T := by
    apply le_antisymm (cut_le _ _ _ _)
    have f : begin B K x T = T := Clock.finish T hB hK _
    exact f.symm.le.trans (le_cut f.le)
  have lines (s : Bool) : (fun t : Fin T => vec (A a) x s t) =
      (fun t : Fin T => vec (A c) x s t) :=
    funext fun t => vec_known e t.isLt (Or.inl (b.symm ▸ t.isLt))
  unfold result
  rw [lines false,lines true]

#print axioms vec_known
#print axioms vec_unit
#print axioms result_eq
end
end Batch2.Run

