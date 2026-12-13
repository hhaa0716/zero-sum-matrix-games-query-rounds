import R5Values
import R5Assemble
import Q5Bounds

namespace RoundBudget
open Real MeasureTheory Paper01 Paper01.FirstReadNormalForm BinaryReduction.WholeWindow
open scoped Classical
noncomputable section
variable {n R h L m : ℕ} {s p q a : ℝ} {D : InputClass} {task : Task}
open Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel Filter
variable {Q C : ℝ}

open Batch2 Thin Review Review.Engine BinaryReduction.FrontTwoBatch

theorem estimate_close
    (algorithm : ∀ {n J T K N m k l D : ℕ} [NeZero n] {H e f q : ℝ} {p : Tuning T},
      0<J → 0<T → 0<K → 0≤H → 2≤n → PilotC n T K N m k l D H e f q p →
      Can (Review.cycle T k l D) (n*q) (1/8)
        (fun (a : Grid n J) (x : ℝ) =>
          |x-Paper01.Upper.IntervalSolver.gameValue (realGame (board a))| ≤ 10/T)) :
    ∃ C : ℝ, 1 ≤ C ∧ Estimation C := by
  obtain ⟨C,hC,supply⟩ := Review.Fine.parametersC
  refine ⟨C,hC,?_⟩
  unfold Estimation
  filter_upwards [supply,ready_event,eventually_ge_atTop (2:ℕ)] with n parms rd hn
  intro nz D s q hs hs2 hq hu
  have h1200 : 1200 ≤ log (n:ℝ) := by linarith [rd.1]
  have sp := (base_conditions h1200 hs).1
  have qp : 0<q := lt_of_lt_of_le (mul_pos (by linarith : 0<C) (by positivity)) hq
  have np : 0<(n:ℝ) := by exact_mod_cast NeZero.pos n
  obtain ⟨N,m,k,l,D₀,H,e,f,p,hH,ok,steps,fit⟩ := parms s q hs hs2 hq hu
  have ht : 0 < time s := Nat.ceil_pos.mpr (by positivity)
  have hk := (stage_length (by linarith : 10 ≤ log (n:ℝ)) ht).1
  obtain ⟨J,hJ,net⟩ := Review.grid_size (by positivity : 0<s/4)
  have g := algorithm hJ ht hk hH hn ok
  exact ⟨_,g.toValue (mul_pos np qp) hJ (by linarith) D,steps⟩

#print axioms estimate_close

end
end RoundBudget

