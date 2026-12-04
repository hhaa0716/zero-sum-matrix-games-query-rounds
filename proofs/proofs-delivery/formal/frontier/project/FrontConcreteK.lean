import FrontConcreteCore
import FrontMainAll
import FrontFeasible

/-! Explicit integer batch counts on the critical curve, starting at k=3. -/
namespace Paper01.FrontConcreteK
open MeasureTheory BinaryReduction.WholeWindow
universe u

theorem batches (t : Task) (k : ℕ) (hk : 3≤k) (R : ℕ)
    (run : FrontRates.Feasible.{u} t (1/(k:ℝ)) (1/(k:ℝ)^2) R) :
    1 + (k-1)*Nat.sqrt (k/2) ≤ R := by
  obtain ⟨hh,hL,ha,hs⟩ := FrontConcreteCore.parameters k hk
  obtain ⟨Ω, spaces, μ, hp, q, budget, family⟩ := run
  let := spaces
  let := hp
  have bound := FrontMain.step_all (Nat.sqrt (k/2)) (k-1) hh hL _ _ ha hs t R q budget μ family
  rw [Nat.mul_comm] at bound
  omega

theorem hundred (t : Task) (R : ℕ)
    (run : FrontRates.Feasible.{u} t (1/100) (1/10000) R) : 694 ≤ R := by
  apply le_trans _ (batches t 100 (by decide) R ?_)
  · have h : 7 ≤ Nat.sqrt (100/2) := Nat.le_sqrt.mpr (by decide)
    omega
  · norm_num at *
    exact run

#print axioms batches
end Paper01.FrontConcreteK
