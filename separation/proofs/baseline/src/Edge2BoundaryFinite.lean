import Edge2BoundaryTree
import Edge2CoarseFinite
import Edge2AdviceCoins

namespace Edge2.Coarse.Stair.Boundary
open Finset MeasureTheory Paper01 Paper01.Adaptive Paper01.PathCollision RangeProof
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.FirstReadNormalForm
noncomputable section
universe u
variable {n d D L k : ℕ} {r : Rates} {p u v x Q : ℝ}
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

theorem finite [IsProbabilityMeasure μ] (hn : 0 < n) (hk : 0 < k)
    (c : Config r p u v d D L) (hx : r.p+r.e+x ≤ u)
    (numeric : loss r p u v n D + (smoothError n n k r p + error n n D r) ≤ 5/12)
    (alg : HaltingColumn n μ x Q ∨ Finds n μ x Q) : (n:ℝ)*d/128 ≤ Q := by
  obtain ⟨ask,out,W,C,run,endpt⟩ := Coarse.enough alg
  let GoodB := fun B : Board n n => ¬poor r B ∧ thick r D B
  let P := priorLaw n n r p
  have hP : Dist P := densityDist c.hr (fun _ => c.hp)
  have le (B : Board n n) : flag (¬GoodB B) ≤ flag (poor r B) + flag (¬thick r D B) := by
    by_cases h : poor r B
    · rw [flag_yes h]
      exact (flag_le _).trans (le_add_of_nonneg_right (flag_nn _))
    rw [flag_no h,zero_add]
    simp only [GoodB,h,not_false_eq_true,true_and,le_refl]
  have prob := hP.mono le
  rw [E_add] at prob
  have bound := prob.trans (add_le_add (smoothBound c.hr c.hp hk n hn) (coverage c.hr c.hp n n D))
  have hard : Advice.Hard n n d P GoodB (ok r u D) (loss r p u v n D) :=
    ⟨hn,c.hd,hP,(Real.exp_pos _).le,(add_le_add le_rfl bound).trans numeric,
      fun t => expectedCost t c⟩
  apply Advice.promised (μ:=μ) hard W C (fun B _ => run B)
  intro w
  obtain ⟨R,stop⟩ := endpt w
  obtain ⟨t,ht⟩ := transcriptTree (m:=n) id decode (ask w) R (fun h => (out w h).val)
  refine ⟨t,fun B good => ⟨?_,(Nat.cast_le.mpr (ht B).2).trans_eq (stop B).2⟩⟩
  intro hw
  let y := out w (observe ask R (board B) w)
  have a : answer B t = y.val := (ht B).1
  rw [a]
  refine ⟨good.2,y.property,?_⟩
  intro i
  rw [← rowPay]
  exact ((stop B).1 hw i).trans ((add_le_add (value good.1) le_rfl).trans hx)
#print axioms finite
end
end Edge2.Coarse.Stair.Boundary