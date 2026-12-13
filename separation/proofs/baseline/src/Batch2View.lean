import Batch2Raw
import Batch2Compiler

/-! Public history = the truncated marked labels and the compatibility
class of the input. A line enters the class immediately if ordinary,
and at the next block boundary otherwise. -/
namespace Batch2.Run
open BinaryReduction.FrontTwoBatch Clock
open scoped Classical
noncomputable section
variable {G : Type} {n T B K t u : ℕ} [NeZero n]
variable {A : G → Board n} {a c : G} {x y : Raw n T}

abbrev Hist (G : Type) (n T : ℕ) := Fin (T+1) × Raw n T × Set G
abbrev View (G : Type) (n T : ℕ) := ℕ × Raw n T × Set G

def line (s : Bool) (A : Board n) (i : Fin n) : Line n :=
  if s then fun j => A (j,i) else fun j => A (i,j)

def seen (B K t : ℕ) (x : Raw n T) (j : ℕ) (s : Bool) :=
  j < cut B K t x ∨ (pick s (step x j)).2 = false

def compat (A : G → Board n) (B K t : ℕ) (a : G) (x : Raw n T) : Set G :=
  {c | ∀ j < t, ∀ s : Bool, seen B K t x j s →
    line s (A a) (pick s (step x j)).1 = line s (A c) (pick s (step x j)).1}

def view (A : G → Board n) (B K t : ℕ) (a : G) (x : Raw n T) : View G n T :=
  (t,trim t x,compat A B K t a x)

def addr (A : G → Board n) (B K t : ℕ) (a : G) (x : Raw n T) : Hist G n T :=
  (⟨min t T,Nat.lt_succ_of_le (min_le_right _ _)⟩,trim t x,compat A B K t a x)

theorem self_mem (A : G → Board n) (B K t : ℕ) (a : G) (x : Raw n T) :
    a ∈ compat A B K t a x := fun _ _ _ _ => rfl

theorem class_mem (h : c ∈ compat A B K t a x) :
    compat A B K t c x = compat A B K t a x := by
  ext d
  constructor
  · intro hd j hj s hs
    exact (h j hj s hs).trans (hd j hj s hs)
  · intro hd j hj s hs
    exact (h j hj s hs).symm.trans (hd j hj s hs)

theorem class_known (A : G → Board n) (B K : ℕ) (a : G) (e : trim t x = trim t y) :
    compat A B K t a x = compat A B K t a y := by
  ext d
  unfold compat
  simp only [Set.mem_ofPred_eq,seen,cut_known B K e]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [step_known e hj]

theorem view_iff : view A B K t a x = view A B K t c y ↔
    trim t x = trim t y ∧ c ∈ compat A B K t a x := by
  simp only [view,Prod.mk.injEq,true_and]
  constructor
  · rintro ⟨e,f⟩; rw [f]; exact ⟨e,self_mem _ _ _ _ _ _⟩
  · rintro ⟨e,f⟩; exact ⟨e,(class_mem f).symm.trans (class_known A B K c e)⟩

theorem addr_iff : addr A B K t a x = addr A B K t c y ↔ view A B K t a x = view A B K t c y := by
  simp only [view,addr,Prod.mk.injEq,true_and]

theorem nested (h : view A B K t a x = view A B K t c y) (l : u ≤ t) :
    view A B K u a x = view A B K u c y := by
  obtain ⟨e,f⟩ := view_iff.mp h
  refine view_iff.mpr ⟨trim_known e l,?_⟩
  intro j hj s hs
  apply f j (hj.trans_le l) s
  exact hs.imp_left fun e => e.trans_le (cut_mono B K x l)

theorem pub {Ω : Type} (A : G → Board n) (B K : ℕ) (input : Ω → G) (path : Ω → Raw n T) :
    Public (fun t w => view A B K t (input w) (path w)) (fun w => charge (path w)) := by
  constructor
  · exact fun _ _ l _ _ h => nested h l
  · exact fun _ _ _ _ h => congrArg Prod.fst h
  · intro j x y e
    dsimp only [charge]
    rw [step_known (view_iff.mp e).1 (Nat.lt_succ_self j)]

theorem addr_trim (A : G → Board n) (B K : ℕ) (a : G) (x : Raw n T) (l : u ≤ t) :
    addr A B K u a (trim t x) = addr A B K u a x :=
  addr_iff.mpr (view_iff.mpr ⟨trim_self l x,self_mem _ _ _ _ _ _⟩)

theorem same_addr (h : view A B K t a x = view A B K t c y) :
    addr A B K (cut B K t x) a x = addr A B K (cut B K t y) c y := by
  rw [← cut_known B K (view_iff.mp h).1]
  exact addr_iff.mpr (nested h (cut_le _ _ _ _))

#print axioms nested
#print axioms pub
#print axioms same_addr
end
end Batch2.Run

