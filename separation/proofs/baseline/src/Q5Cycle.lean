import Q5Timing
import Q5Link
import R5Numerics

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k K T : ℕ} {X Y I : Type} {q e q' e' c : ℝ}

open Review.Engine
variable {b P d : ℝ}

variable {H E₀ F₀ V : ℝ} {R : ℕ → ℕ}

variable [NeZero n] {N D l : ℕ} {p : Tuning T} {f : ℝ}
open Timed

def periodic (hJ : 0<J) (hK : 0<K) (h : PilotC n T K N m k l D H e f q p) :
    Line n J T K p (p.high + reserve p D) (fixed p D f) (variableCost p D f) 8
      (wave D k l) where
  Data := fun t => Slot t (t%D)
  first := fun b => .ready (Tuning.first b)
  kept := Slot.kept
  seed := fun _ => rfl
  cost := billed p D
  risk := Slot.risk p.d
  pos := fun _ A F i v z => risk_nn p A F i v z
  low := fun ht A F i v w z _ => bill_bound p D A F i v w z ht
  initial := bill_origin p D
  stable := fun A F F' i v w z y => bill_stable p D A F F' i v w z y
  final := fun A F i v z hz => risk_end p A F i v z hz.2
  step := fun ht F Z i v z z' S pay safe pos =>
    multi p hJ hK ht h.period F Z i v S (fun a => cmp (board a) i)
      (fun a => (cmp_light (board a)).1 i) z z' pay safe pos h.bounds.1 h.bounds.2 h.rare h.long h.short

theorem pilotC (hJ : 0<J) (hT : 0<T) (hK : 0<K) (hH : 0≤H)
    (hn : 2≤n) (h : PilotC n T K N m k l D H e f q p) :
    Can (cycle T k l D) (n*q) (1/8) (fun (a : Grid n J) (x : ℝ) =>
      |x-Paper01.Upper.IntervalSolver.gameValue (realGame (board a))| ≤ 10/T) := by
  have nn : 0 ≤ 2*n*fixed p D f+2*variableCost p D f := by
    have := p.lo;have := p.pp;have := p.cp;have := shrink_pos p.L
    have := shrink_pos f;have := p.bl.trans_le h.bounds.1
    unfold Timed.fixed variableCost
    positivity
  have y := (periodic hJ hK h).solve hJ hT hK (add_nonneg p.hi (reserve_nn p))
    hH hn h.staged h.seed nn h.cap h.hard h.risk
  rw [show (8:ℝ)+2=10 by norm_num] at y
  exact y

#print axioms pilotC
end
end Review

