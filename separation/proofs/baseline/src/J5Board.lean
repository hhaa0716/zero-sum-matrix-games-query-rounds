import J5Lower
import J5Walsh
import T4Pair
namespace J5Hard
open Matched J5Hull Finset Real
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] [Nonempty J] {k n N : ℕ}

variable {m h : ℕ}

structure Layout (I : Type) (n : ℕ) where
  put : I → Fin n
  get : Fin n → I
  ok : ∀ i, get (put i) = i

theorem fit {I : Type} [Fintype I] [Nonempty I] (small : Fintype.card I ≤ n) :
    Nonempty (Layout I n) := by
  let g : Fin (Fintype.card I) ↪ Fin n := ⟨Fin.castLE small, Fin.castLE_injective _⟩
  let f : I ↪ Fin n := (Fintype.equivFin I).toEmbedding.trans g
  exact ⟨⟨f,Function.invFun f,Function.leftInverse_invFun f.injective⟩⟩

def atom (x : ℝ) (a b : Bool) : Bool :=
  if x = 1 then true else if x = -1 then false else a == b

def tri (x : ℝ) := x = -1 ∨ x = 0 ∨ x = 1

theorem binary {x : ℝ} (hx : tri x) (a : Bool) :
    Matched.val (atom x a true) + Matched.val (atom x a false) = 1+x ∧
    Matched.val (atom x true a) + Matched.val (atom x false a) = 1+x := by
  rcases hx with rfl|rfl|rfl <;> cases a <;> norm_num [atom,Matched.val]

abbrev Rows (m k h n : ℕ) := Layout (R m k h × Bool) n
abbrev Cols (k h n : ℕ) := Layout (C k h × Bool) n

def harm [NeZero k] (A : Data m k (Word h)) : R m k h → C k h → ℝ
  | .inl i => signal (A i)
  | .inr (.inl (a,q)) => carrier a q
  | .inr (.inr (a,l)) => exchange a l

variable [NeZero k] (r : Rows m k h n) (d : Cols k h n) (A : Data m k (Word h))
theorem legal (u : R m k h) (v : C k h) : tri (harm A u v) := by
  rcases u with i|⟨a,q⟩|⟨a,l⟩
  · simp only [tri,harm,signal,observe,rad];split_ifs <;> simp
  · by_cases e : q=neutral h
    · simp [tri,harm,carrier,e]
    have y : rad (a v.1)^2 = 1 := by unfold rad;split <;> norm_num
    have x : (harm A (.inr (.inl (a,q))) v)^2=1 := by
      rw [harm,carrier,if_neg e,mul_pow,y,unit,one_mul]
    rw [←label x]
    unfold tri rad;split <;>simp
  · simp only [tri,harm,exchange,rad];split_ifs <;> norm_num

def game : Board n := fun c =>
  atom (harm A (r.get c.1).1 (d.get c.2).1) (r.get c.1).2 (d.get c.2).2

def charge (i : Fin m) (c : Cell n) := (r.get c.1).1 = Sum.inl i

theorem localize (i : Fin m) :
    localInput (fun z => game r d (Function.update A i z)) (charge r i) := by
  intro c
  constructor
  · intro ne
    refine ⟨game r d A c,fun z => ?_⟩
    simp only [game]
    unfold charge at ne
    cases e : (r.get c.1).1 with
    | inl a =>
      have h : a ≠ i := fun ha => ne (by rw [e,ha])
      rw [harm,harm,Function.update_of_ne h]
    | inr a => rcases a with ⟨a,q⟩|⟨a,l⟩ <;> rfl
  · intro e
    refine ⟨(d.get c.2).1.1,(d.get c.2).1.2,
      fun x => atom x (r.get c.1).2 (d.get c.2).2,fun z => ?_⟩
    unfold charge at e
    simp only [game,e,harm,Function.update_self,signal]

omit [NeZero k] in
theorem disjoint (c : Cell n) : ∑ i, flag (charge r i c) ≤ 1 := by
  cases e : (r.get c.1).1 with
  | inl a =>
    have eq (i : Fin m) : flag (charge r i c) = if a=i then 1 else 0 := by
      by_cases h : a=i <;> simp [flag,charge,e,h]
    simp [eq]
  | inr _ => simp [flag,charge,e]

variable [NeZero n]
def opt := Bandit.Game.make (table (game r d A)) (by intro i j;unfold table Matched.val;split <;> simp)

theorem mincol (c : C k h) :
    2*value (game r d A) - 1 ≤
      ∑ i, (opt r d A).p i * harm A (r.get i).1 c := by
  let g := opt r d A
  have e (b : Bool) : value (game r d A) ≤
      ∑ i, g.p i * Matched.val (atom (harm A (r.get i).1 c) (r.get i).2 b) := by
    have low : g.v ≤ ∑ i, g.p i * table (game r d A) i (d.put (c,b)) := g.low _
    have eq : g.v = value (game r d A) := g.exact
    simp only [eq,table,game,d.ok] at low ⊢
    exact low
  have z := add_le_add (e true) (e false)
  rw [←sum_add_distrib] at z
  simp only [←mul_add,fun i => (binary (legal A (r.get i).1 c) (r.get i).2).1] at z
  simp only [mul_add,mul_one,sum_add_distrib,g.hp.2] at z
  change _ ≤ ∑ i, g.p i * _
  linarith

theorem maxrow (u : R m k h) :
    (∑ j, (opt r d A).q j * harm A u (d.get j).1) ≤
      2*value (game r d A) - 1 := by
  let g := opt r d A
  have e (a : Bool) : (∑ j, g.q j * Matched.val (atom (harm A u (d.get j).1) a (d.get j).2)) ≤
      value (game r d A) := by
    have up : (∑ j, g.q j * table (game r d A) (r.put (u,a)) j) ≤ g.v := g.hi _
    have eq : g.v = value (game r d A) := g.exact
    simp only [eq,table,game,r.ok] at up ⊢
    exact up
  have z := add_le_add (e true) (e false)
  rw [←sum_add_distrib] at z
  simp only [←mul_add,fun j => (binary (legal A u (d.get j).1) (d.get j).2).2] at z
  simp only [mul_add,mul_one,sum_add_distrib,g.hq.2] at z
  change (∑ j, g.q j * _) ≤ _
  linarith

#print axioms maxrow
#print axioms mincol
#print axioms localize
end
end J5Hard