import J5Paired

namespace Review.Engine.Paired
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η H : ℝ}

variable [NeZero n] (u : Bool → Fin n)

def atLabel (i : Label n) : Label n := (i.1,Equiv.swap (u i.1) 0 i.2)
def atCell (c : Cell n) : Cell n := (Equiv.swap (u true) 0 c.1,Equiv.swap (u false) 0 c.2)
def atGrid (a : Grid n J) : Grid n J := fun c => a (atCell u c)

@[simp] theorem label_twice (i : Label n) : atLabel u (atLabel u i) = i := by simp [atLabel]
@[simp] theorem cell_twice (c : Cell n) : atCell u (atCell u c) = c := by simp [atCell]
@[simp] theorem grid_twice (a : Grid n J) : atGrid u (atGrid u a) = a := by
  funext c;simp [atGrid]

def lab : Equiv.Perm (Label n) := (show Function.Involutive (atLabel u) from label_twice u).toPerm
def cell : Equiv.Perm (Cell n) := (show Function.Involutive (atCell u) from cell_twice u).toPerm
def perm : Equiv.Perm (Grid n J) := (show Function.Involutive (atGrid u) from grid_twice u).toPerm

def moveW (W : Weights n) : Weights n := fun i => W (atLabel u i)

theorem loss_move (W : Weights n) : loss (moveW u W) = loss W :=
  congrArg (· / (n:ℝ)^4) (Equiv.sum_comp (lab u) W)
theorem healthy_move {W : Weights n} (h : Healthy W) : Healthy (moveW u W) :=
  ⟨fun _ => h.1 _,(loss_move u W).trans_lt h.2⟩

def moveI (I : Input n) : Input n := ⟨moveW u I.W,I.S.map (lab u).toEmbedding⟩
def moveR (x : Result n K) : Result n K := ⟨atCell u ∘ x.f,x.z,moveW u x.W⟩

theorem ok (I : Input n) (h : Healthy I.W) (mem : ∀ b,(b,u b) ∈ I.S)
    (sz : I.S.card≤N) : Ok N (moveI u I) := by
  refine ⟨healthy_move u h,fun b => ?_,?_⟩
  · exact mem_map.mpr ⟨(b,u b),mem b,show atLabel u (b,u b) = (b,0) by simp [atLabel]⟩
  · simpa only [moveI,card_map] using sz

theorem center_move (a : Grid n J) (f : Path n K) :
    center (board a) (atCell u ∘ f) = center (board (atGrid u a)) f := rfl

theorem dev_move (a : Grid n J) (f : Path n K) (i : Label n) :
    dev (board a) (atCell u ∘ f) i = dev (board (atGrid u a)) f (atLabel u i) := by
  have e (j : Fin K) : score (board (atGrid u a)) (f j) (atLabel u i) =
      score (board a) ((atCell u ∘ f) j) i := by
    rcases i with ⟨b,k⟩
    cases b <;> simp [score,atLabel,atGrid,Thin.play,Thin.hit,realGame,board,atCell]
  simp only [dev,center_move,e]
  rfl

theorem back (I : Input n) (i : Label n) (h : i ∈ (moveI u I).S) :
    atLabel u i ∈ I.S := by
  obtain ⟨j,hj,e⟩ := mem_map.mp h
  change atLabel u j = i at e
  rw [←e,label_twice];exact hj

theorem cert (I : Input n) (a : Grid n J) (x : Result n K)
    (h : Cert T t (moveI u I) (atGrid u a) x) :
    Cert T t I a (moveR u x) := by
  refine ⟨h.1,healthy_move u h.2.1,?_,?_⟩
  · intro i hi
    have b := h.2.2.1 (atLabel u i) (mem_map.mpr ⟨i,hi,rfl⟩)
    change dev (board a) (atCell u ∘ x.f) i ≤ _
    rw [dev_move]
    simpa only [moveI,moveR,token,moveW,label_twice] using b
  · intro j
    obtain ⟨p,q⟩ := h.2.2.2 j
    exact ⟨back u I _ p,back u I _ q⟩

#print axioms cert
end
end Review.Engine.Paired