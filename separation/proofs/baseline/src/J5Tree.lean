import J5Actor
namespace Review.Engine.Paired
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η H : ℝ}


abbrev Entry (n K : ℕ) := Team n × Path n K
abbrev Key (n T K : ℕ) := Fin T × (Fin T → Entry n K)
abbrev Reply (n : ℕ) := Bool × Team n
abbrev Script (n T K : ℕ) := Key n T K → Reply n
abbrev World (n J T K : ℕ) := Grid n J × Script n T K

structure Page (n K : ℕ) where
  I : Input n
  book : ℕ → Entry n K
  done : ℕ
  active : Bool

def start [NeZero n] (K : ℕ) (u : Team n) : Page n K :=
  ⟨⟨fun _ => 1,u⟩,fun _ => (∅,fun _ => (0,0)),0,true⟩

def fit (N : ℕ) (u : Team n) := ∀ a : Bool, (u.filter fun i => i.1=a).card ≤ N
def live (N : ℕ) (x : Page n K) := x.active = true ∧ fit N x.I.S

theorem fits {u : Team n} (h : fit N u) : u.card ≤ 2*N := by
  have e : u = (u.filter fun i => i.1=true) ∪ (u.filter fun i => i.1=false) := by
    ext i
    cases hi : i.1 <;> simp [hi]
  rw [e,two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (h true) (h false))

def write (x : Page n K) (y : Result n K) (t : ℕ) : ℕ → Entry n K :=
  Function.update x.book t (x.I.S,y.f)

def key (x : Page n K) (y : Result n K) (ht : t<T) : Key n T K :=
  (⟨t,ht⟩,fun j => write x y t j.val)

def advance (x : Page n K) (y : Result n K) (d : Reply n) (t : ℕ) : Page n K :=
  ⟨⟨y.W,x.I.S ∪ d.2⟩,write x y t,t+1,d.1⟩

def playOne (x : Page n K) (P : Plan n J 4096 (Result n K)) (ht : t<T)
    (a : World n J T K) : Page n K :=
  advance x (P.out a.1) (a.2 (key x (P.out a.1) ht)) t

/-- A computation may only consult the screener after the public history is fixed. -/
inductive Tree (N : ℕ) : ℕ → ℕ → Page n K → (World n J T K → Page n K) → Prop where
  | halt {x : Page n K} {t b : ℕ} (h : b=0 ∨ ¬live N x ∨ ¬Valid (2*N) x.I) :
      Tree N t b x (fun _ => x)
  | node {x : Page n K} {t b : ℕ} (ht : t<T) (go : live N x) (P : Plan n J 4096 (Result n K))
      (cap : ∀ a, (paid P.ask a 4096:ℝ) ≤ fee n T K (2*N))
      (F : Page n K → World n J T K → Page n K)
      (tail : ∀ z, Tree N (t+1) b z (F z)) :
      Tree N t (b+1) x (fun a => F (playOne x P ht a) a)

variable [NeZero n]
inductive Trace (N : ℕ) (u : Team n) (a : World n J T K) : Page n K → Prop where
  | init (gu : guarded u) (ok : Healthy (start K u).I.W) : Trace N u a (start K u)
  | step {x : Page n K} (h : Trace N u a x) {t : ℕ} (ht : t<T) (done : x.done=t)
      (go : live N x) (y : Result n K) (good : Cert T t x.I a.1 y) :
      Trace N u a (advance x y (a.2 (key x y ht)) t)

variable {u : Team n} {a : World n J T K} {x : Page n K}

theorem Trace.valid (h : Trace N u a x) : Healthy x.I.W ∧ guarded x.I.S ∧ u ⊆ x.I.S := by
  induction h with
  | init gu ok => exact ⟨ok,gu,Subset.rfl⟩
  | step _ _ _ _ _ good ih =>
    refine ⟨good.2.1,?_,ih.2.2.trans subset_union_left⟩
    intro b
    obtain ⟨i,hi⟩ := ih.2.1 b
    exact ⟨i,mem_union_left _ hi⟩

def Sound (N t : ℕ) (u : Team n) (a : World n J T K) (x : Page n K) :=
  Trace N u a x ∧ x.done≤t ∧ (live N x → x.done=t)

def debt (N t : ℕ) (u : Team n) (a : World n J T K) (x : Page n K) :=
  if Sound N t u a x then loss x.I.W else 1

theorem debt_le : debt N t u a x ≤ 1 := by
  unfold debt
  split
  · rename_i h
    exact h.1.valid.1.2.le
  · exact le_rfl

theorem debt_ge : 0 ≤ debt N t u a x := by
  unfold debt
  split
  · rename_i h
    exact healthy_nn h.1.valid.1
  · exact zero_le_one

theorem debt_step (h : Sound N t u a x) (go : live N x) (ht : t<T)
    (P : Plan n J 4096 (Result n K)) :
    debt N (t+1) u a (playOne x P ht a) ≤
      if Cert T t x.I a.1 (P.out a.1) then loss (P.out a.1).W else 1 := by
  split
  next ok =>
    have g : Sound N (t+1) u a (playOne x P ht a) :=
      ⟨h.1.step ht (h.2.2 go) go _ ok,le_rfl, fun _ => rfl⟩
    rw [debt,if_pos g]
    exact le_rfl
  next => exact debt_le

#print axioms Trace.valid
#print axioms debt_step
end
end Review.Engine.Paired