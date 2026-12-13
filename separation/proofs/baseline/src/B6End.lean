import Batch2Exists
import B6Caps
import B6Blocks
import C5Rates

namespace Complexity
open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch
open BinaryReduction.WholeWindow MeasureTheory Bandit Filter Real RangeProof
noncomputable section
universe u
variable {n : ℕ} [NeZero n] {D : InputClass} {s Q : ℝ} {t : BinaryReduction.WholeWindow.Task}

theorem appendixA {β : ℝ} (hb : 0<β) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D s, 0<s → s≤(n:ℝ)^(-β) →
      ∃ R : ℕ, Exact n D s R (40000000000000*n*Dcost n s) ∧
        (R:ℝ) ≤ 25600000*s^(-(2:ℝ)/3)*log n ∧ (R:ℝ) ≤ 25600000/s := by
  filter_upwards [scales hb] with k hk
  intro nz D s hs hs1
  let T := duration k s
  let r := s^((2:ℝ)/3)
  obtain ⟨p,l,e,sm,b,hu⟩ := hk.2 s hs hs1
  have hl := hk.1
  have kp := np k
  have dl := dlow k hs hu
  have dp : 0 < Dcost k s := by linarith
  have tu : (T:ℝ) ≤ 100000000002*Dcost k s := time_le k hs hu
  have main : ∃ R : ℕ, Exact k D s R (40000000000000*k*Dcost k s) ∧
      (R:ℝ)*r ≤ 25600000*log k := by
    by_cases ht : T < k
    · obtain ⟨B,K,param,H⟩ := params k hs hu ht hl p l sm e
      obtain ⟨J,hj,tar⟩ := target k hs hu ht
      let : NeZero T := ⟨param.t.ne'⟩
      have pc : Batch2.Parameters k T B K (Batch2.resolution k T) := param
      have hit := transfer D pc hj tar (Batch2.exists_simulator pc hj)
      obtain ⟨ro,cost⟩ := budget pc.b pc.large H p
      refine ⟨_,hit.more (cost.trans ?_),ro⟩
      nlinarith only [mul_le_mul_of_nonneg_left tu kp.le,
        mul_nonneg kp.le dp.le]
    · refine ⟨1,(everything (n:=k) D hs).more ?_,?_⟩
      · have ge : (k:ℝ) ≤ T := by exact_mod_cast (le_of_not_gt ht)
        nlinarith only [mul_le_mul_of_nonneg_left (ge.trans tu) kp.le,mul_nonneg kp.le dp.le]
      · push_cast;rw [one_mul];change r ≤ 1 at l;linarith
  obtain ⟨R,hit,ro⟩ := main
  have rr : (R:ℝ) ≤ 25600000/s := by
    rw [le_div_iff₀ hs]
    apply le_of_mul_le_mul_right _ (show 0<r from p)
    change s*log k ≤ r at b
    linarith only [mul_le_mul_of_nonneg_left ro hs.le,b]
  refine ⟨R,hit,?_,rr⟩
  · rw [neg_div,Real.rpow_neg hs.le]
    change (R:ℝ) ≤ 25600000*r⁻¹*log k
    apply le_of_mul_le_mul_right _ (show 0<r from p)
    apply ro.trans_eq
    have pr : 0<r := p
    field_simp

#print axioms appendixA
end
end Complexity

