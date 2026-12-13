import T4Tape
import Batch2Decode

namespace Bandit
open Batch2 Real Finset
noncomputable section
variable {n : ℕ} [NeZero n]

structure Game (n : ℕ) where
  A : Fin n → V n
  good : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1
  p : V n
  q : V n
  v : ℝ
  hp : Prob p
  hq : Prob q
  low : ∀ j, v ≤ E p (fun i => A i j)
  hi : ∀ i, E q (A i) ≤ v

def Game.make (A : Fin n → V n) (h : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1) : Game n :=
  let g := restricted (fun j i => A i j)
  ⟨A,h,g.p.val,g.q.val,g.w,g.p.property,g.q.property,g.low,g.high⟩

omit [NeZero n] in
open Paper01.Upper.IntervalSolver in
theorem Game.exact (g : Game n) : g.v = gameValue g.A := by
  have h := bounds_value (A:=g.A) (x:=⟨g.p,g.hp⟩) (y:=⟨g.q,g.hq⟩)
    (l:=g.v) (u:=g.v) g.low g.hi
  exact le_antisymm h.1 h.2

abbrev Books := Book × Book
def value (n : ℕ) (c : Books) := score n c.1 + score n c.2
def track (g : Game n) (η : ℝ) (s : Run n) (c : Books) (a : Pair n) : Books :=
  ⟨add η s.row g.p (fun i => 1-g.A i a.2.1) c.1 a.1,
   add η s.col g.q (g.A a.1.1) c.2 a.2⟩

def Inv (g : Game n) (η : ℝ) (k : ℕ) (s : Run n) (c : Books) :=
  Caps g.p s.row c.1 (η*(k*g.v-s.total)) ∧ Caps g.q s.col c.2 (η*(s.total-k*g.v))

omit [NeZero n] in
theorem opp (g : Game n) (j i : Fin n) : 1-g.A i j ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by linarith [(g.good i j).2],by linarith [(g.good i j).1]⟩

theorem nextInv {g : Game n} {η : ℝ} {s : Run n} {c : Books} {k : ℕ}
    (h : Inv g η k s c) (he : 0 ≤ η) (a : Pair n) :
    Inv g η (k+1) (advance g.A η s a) (track g η s c a) := by
  have low : g.v-g.A a.1.1 a.2.1 ≤ (1-g.A a.1.1 a.2.1)-E g.p (fun i => 1-g.A i a.2.1) := by
    rw [E_sub,E_const g.hp]
    linarith [g.low a.2.1]
  have high : g.A a.1.1 a.2.1-g.v ≤ g.A a.1.1 a.2.1-E g.q (g.A a.1.1) := by
    linarith [g.hi a.1.1]
  unfold Inv;dsimp only [advance,track]
  push_cast
  rw [show η*((k+1)*g.v-(s.total+g.A a.1.1 a.2.1)) =
    η*(k*g.v-s.total)+η*(g.v-g.A a.1.1 a.2.1) by ring,
    show η*(s.total+g.A a.1.1 a.2.1-(k+1)*g.v) =
    η*(s.total-k*g.v)+η*(g.A a.1.1 a.2.1-g.v) by ring]
  exact ⟨extend (l:=fun i => 1-g.A i a.2.1) a.1 h.1 low (opp g _ _).1 he,
    extend (l:=g.A a.1.1) a.2 h.2 high (g.good _ _).1 he⟩

theorem totalStep (g : Game n) (η : ℝ) (s : Run n) (c : Books) :
    E (dice s) (fun a => value n (track g η s c a)) ≤ value n c + 24*η^2*n := by
  have h1 := E_mono (pl s.col) (fun a =>
    step η s.row c.1 g.hp (opp g a.1))
  have h2 := E_mono (pl s.row) (fun a =>
    step η s.col c.2 g.hq (g.good a.1))
  rw [E_const (pl s.col)] at h1
  rw [E_const (pl s.row)] at h2
  unfold value dice
  rw [E_add,flipE,prodE]
  exact (add_le_add h1 h2).trans_eq (by ring)

theorem terminal {g : Game n} {η : ℝ} {s : Run n} {c : Books} {k : ℕ}
    (h : Inv g η k s c) :
    η*|s.total-k*g.v| * √(n:ℝ) ≤ value n c := by
  obtain ⟨h1,b1⟩ := safe g.hp h.1
  obtain ⟨h2,b2⟩ := safe g.hq h.2
  unfold value
  rw [abs_eq_max_neg]
  rcases le_total (s.total-k*g.v) (-(s.total-k*g.v)) with r|r
  · rw [max_eq_right r];linarith
  · rw [max_eq_left r];linarith

#print axioms Game.exact
#print axioms nextInv
#print axioms totalStep
#print axioms terminal
end
end Bandit

