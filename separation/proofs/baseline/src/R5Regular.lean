import FrontBitWitness
import R5Public

namespace PublicRounds
open Edge2 hiding mean avg
open Edge2.Advice Finset Real MeasureTheory Paper01 Paper01.Adaptive Paper01.PathCollision
open Paper01.ValueQueryModel Paper01.FirstReadNormalForm Paper01.Upper.IntervalSolver
open Paper01.FrontBitPay
open scoped Classical
noncomputable section
variable {n N h l m L d K R : ℕ} {s q a : ℝ}

variable {A : MatrixInput N} {B : MatrixInput (N*d)}

def push {I J : Type} [Fintype I] [Fintype J] (f : I → J) (x : Mix I) :=
  (⟨send f x.val,sendDist f (show Dist x.val from x.property)⟩ : Mix J)

def collapse (x : Mix (Fin (N*d))) : Mix (Fin N) :=
  push (fun i => (finProdFinEquiv.symm i).1) x

theorem regular_down [NeZero d] (reg : Regular A B) (y : Mix (Fin (N*d))) (q : ℝ)
    (hy : upper (arr B) y q) : upper (arr A) (collapse y) q := by
  intro i
  change E (send (fun k : Fin (N*d) => (finProdFinEquiv.symm k).1) y.val) (arr A i) ≤ q
  rw [sendE]
  have col (k : Fin (N*d)) :
      (∑ a : Fin d, arr B (idx i a) k) = (d:ℝ)*arr A i (finProdFinEquiv.symm k).1 := by
    obtain ⟨⟨j,b⟩,rfl⟩ := finProdFinEquiv.surjective k
    rw [Equiv.symm_apply_apply]
    unfold arr
    exact_mod_cast reg.col_sum i j b
  have e := sum_le_sum (s:=univ) (fun a _ => hy (idx i a))
  unfold mean at e
  rw [sum_comm] at e
  simp only [←mul_sum,col,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<d by exact_mod_cast NeZero.pos d)
  unfold E
  rw [mul_sum]
  simpa only [mul_left_comm (d:ℝ)] using e

def lift [NeZero d] (x : Mix (Fin N)) : Mix (Fin (N*d)) :=
  push finProdFinEquiv
    ⟨fun v => x.val v.1 * avg d v.2,
      bothDist (show Dist x.val from x.property) (avgDist (NeZero.pos d))⟩

theorem regular_up [NeZero d] (reg : Regular A B) (y : Mix (Fin N)) (q : ℝ)
    (hy : upper (arr A) y q) : upper (arr B) (lift y) q := by
  intro k
  obtain ⟨⟨i,a⟩,rfl⟩ := finProdFinEquiv.surjective k
  change E (send finProdFinEquiv (fun v : Fin N × Fin d => y.val v.1 * avg d v.2))
    (arr B (idx i a)) ≤ q
  rw [sendE,E_both]
  have row (j) : E (avg d) (fun v => arr B (idx i a) (finProdFinEquiv (j,v))) = arr A i j := by
    have e : (∑ b : Fin d, arr B (idx i a) (finProdFinEquiv (j,b))) = (d:ℝ)*arr A i j := by
      unfold arr
      exact_mod_cast reg.row_sum i j a
    unfold E avg
    rw [←mul_sum,e,one_div,inv_mul_cancel_left₀ (by exact_mod_cast NeZero.ne d : (d:ℝ)≠0)]
  simp only [row]
  exact hy i

#print axioms regular_down
#print axioms regular_up
end
end PublicRounds

