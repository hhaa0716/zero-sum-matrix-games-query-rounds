import GapNoiseCoupled
import GapCut
import FrontHistLocal

namespace Paper01.GapThresholdPay
noncomputable section
open Finset FrontBlind Upper Upper.IntervalSolver Upper.DenseTransfer Upper.ZeroError
open GapNoise GapNoiseCoupled GapNoiseJoint
variable {n k : ℕ} {σ : Type*} [Fintype σ]

theorem empirical_dot (hk : 0 < k) (w v : Fin n → ℝ) (a : Fin k → Fin n) :
    error w v a = dot (empiricalMix hk a).val v - dot w v := by
  change SamplingNet.empirical v a - dot w v = _
  rw [← empirical_mean hk]
  rfl

theorem edge {A : Fin n → Fin n → ℝ} {bs bl : ℝ}
    (S : GapCut.Stage A bs bl) (hk : 0 < k)
    (laws : List (Record k σ (Fin n) (Fin n)) → Law σ (Fin n) (Fin n))
    (r : List (Record k σ (Fin n) (Fin n))) (a : Record k σ (Fin n) (Fin n))
    (hx : S.x = (laws r).rows a.1) (hy : S.y = (laws r).cols a.1) (u z : Fin n → ℝ) :
    GapCut.noise S u (empiricalMix hk a.2.1).val z (empiricalMix hk a.2.2).val =
      |score u (rowError A laws r a)| + |score z (colError A laws r a)| := by
  have row : score u (rowError A laws r a) =
      pay A u (empiricalMix hk a.2.2).val - pay A u S.y := by
    unfold score rowError
    simp_rw [empirical_dot hk, ← hy]
    unfold pay dot
    simp only [mul_sub, Finset.sum_sub_distrib]
  have col : score z (colError A laws r a) =
      pay A (empiricalMix hk a.2.1).val z - pay A S.x z := by
    unfold score colError
    simp_rw [empirical_dot hk, ← hx]
    unfold pay
    rw [← dot_swap (empiricalMix hk a.2.1).val z A, ← dot_swap S.x z A]
    unfold dot
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [row,col]
  rfl

#print axioms edge
end
end Paper01.GapThresholdPay
