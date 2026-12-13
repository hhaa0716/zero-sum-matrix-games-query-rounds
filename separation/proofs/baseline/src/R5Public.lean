import FrontBitRates
import Edge2AdviceCoarse

namespace PublicRounds
open Edge2 Edge2.Advice Finset Real MeasureTheory Paper01 Paper01.Adaptive Paper01.PathCollision
open Paper01.ValueQueryModel Paper01.FirstReadNormalForm Paper01.Upper.IntervalSolver
open Paper01.FrontBitPay
open scoped Classical
noncomputable section
variable {n N h l m L d K R : ℕ} {s q a : ℝ}

variable {p : Public n K} (b : Blocks p Unit (Fin N) (Fin N))
variable [NeZero N]

def bits (A : MatrixInput N) : Edge2.Board N N := fun i j => decide (A i j=1)
def copied (A : MatrixInput N) : MatrixInput n := game b (coarseMap N) (bits A)

omit [NeZero N] in
theorem bits_eq {A : MatrixInput N} (ha : NearModel.Binary A) (i : Fin N) :
    Advice.val (coarseMap N) (bits A) i = arr A i := by
  funext j
  rcases ha i j with e|e <;> simp [Advice.val,coarseMap,bits,bit,arr,e]

def address := read b (coarseMap N)
def receipt (c : Cell n) (x : ℚ) := decode b (coarseMap N) c (decide (x=1))

theorem cost_map (A : MatrixInput N) (c : Cell n) :
    copied b A c.1 c.2 = receipt b c (A (address b c).1 (address b c).2) := rfl

theorem promise_copy (hK : 0<K) {A : MatrixInput N} (ha : NearModel.Binary A)
    (y : Mix (Fin N)) (hy : upper (arr A) y (1/(K:ℝ))) :
    Promised p (copied b A) := by
  apply promise b (coarseMap N) hK (B:=bits A) (z:=y.val) (show Dist y.val from y.property)
  intro i g
  have e : multiplicity b g = K := by simp [Advice.multiplicity,Edge2.flag]
  rw [e,bits_eq ha]
  have v := hy i
  rw [le_div_iff₀ (by positivity),mul_comm] at v
  exact v

omit [NeZero N] in
def reduce (y : Mix (Fin n)) : Mix (Fin N) :=
  ⟨send b.cols y.val,sendDist b.cols (show Dist y.val from y.property)⟩

theorem security_copy {A : MatrixInput N} (ha : NearModel.Binary A)
    (prom : Promised p (copied b A)) {y : Mix (Fin n)} (win : Secure s (copied b A) y) :
    upper (arr A) (reduce b y) (1/(K:ℝ)+s) := by
  intro i
  have a := decoded b (coarseMap N) (bits A) win prom i
  rw [Fintype.card_unit,Nat.cast_one,one_mul,bits_eq ha] at a
  exact a

#print axioms cost_map
#print axioms promise_copy
#print axioms security_copy
end
end PublicRounds

