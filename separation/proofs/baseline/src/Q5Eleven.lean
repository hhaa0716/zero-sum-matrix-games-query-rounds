import Q5Link
import Q5Single

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k K T : ℕ} {X Y I : Type} {q e q' e' c : ℝ}

open Review.Engine
variable {b P d : ℝ}

variable {H E₀ F₀ V : ℝ} {R : ℕ → ℕ}

variable [NeZero n] {N : ℕ}

def single (p : Tuning T) (hJ : 0<J) (hK : 0<K)
    (steps : RoundBudget.star p.L+1 < RoundBudget.star p.b + k) :
    Line n J T K p p.high (p.low+p.P*shrink p.L+p.c*p.m) (64/p.m) 4 (fun _ => 1+k) where
  Data := Meter
  first := Tuning.first
  kept := Meter.kept
  seed := fun _ => rfl
  cost := p.price
  risk := backup p.d
  pos := fun _ A F i v z => backup_nn p.dp.le A F i v z
  low := by
    intro t ht A F i v w z _
    exact add_le_add le_rfl (p.floor v _ ht)
  initial := p.origin
  stable := by
    intro t A F F' i v w z h
    rw [Tuning.price,Tuning.price,backup,backup,hot_equal A h,
      tally_same A h i 0 v.start v.le,tally_same A h i v.start t le_rfl]
  final := fun A F i v z hz => backup_final p.dp.le A F i v hz.2
  step := fun ht F Z i v z z' S pay safe pos =>
    p.move hJ hK ht i v F Z S (fun a => cmp (board a) i)
      (fun a => (cmp_light _).1 _) z z' pay safe pos steps

theorem pilot11 (p : Tuning T) (hJ : 0<J) (hT : 0<T) (hK : 0<K) (hH : 0≤H)
    (hn : 2≤n) (op : Staged n T K) (seed : Seeding n T K m H e)
    (steps : RoundBudget.star p.L+1 < RoundBudget.star p.b + k)
    (cap : 1 ≤ p.P*((N:ℝ)-H)) (hard : 1 ≤ p.c*q)
    (err : e + (2*(n:ℝ)/(n:ℝ)^4 + 2*p.d + p.P*(m+2:ℝ)+p.high*T*H) +
      T*(stageRisk n K + p.c*Engine.stageCost n T K N +
        (2*n*(p.low+p.P*shrink p.L+p.c*p.m)+2*(64/p.m))) ≤ e') :
    Can (T*(4096+(1+k))) q e' (fun (a : Grid n J) (x : ℝ) =>
      |x-Paper01.Upper.IntervalSolver.gameValue (realGame (board a))| ≤ 6/T) := by
  have nn : 0 ≤ 2*n*(p.low+p.P*shrink p.L+p.c*p.m)+2*(64/p.m) := by
    have := p.lo;have := p.pp;have := p.cp;have := shrink_pos p.L
    positivity
  have h := (single (n:=n) p hJ hK steps).solve hJ hT hK p.hi hH hn op seed nn cap hard err
  rw [sum_const,card_range,smul_eq_mul,show (4:ℝ)+2=6 by norm_num] at h
  exact h

#print axioms pilot11
end
end Review

