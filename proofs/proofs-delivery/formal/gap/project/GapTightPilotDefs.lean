import TightValueMain

/-! A finite, input-independent pilot for localization of a binary game value.
The ideal process succeeds with probability 11/12 and the finite
candidate simulation loses at most 1/12. -/
namespace Paper01.GapTightPilot
open MeasureTheory Adaptive ValueQueryModel PathCollision BinaryReduction.WholeWindow
open TightActualBinary TightMW TightPool TightBlock FrontPrivatePath
open scoped Classical
noncomputable section

structure Pilot (n : ℕ) [NeZero n] (u : ℝ) (R Q : ℕ) where
  Ω : Type
  [instFinite : Fintype Ω]
  [instMeas : MeasurableSpace Ω]
  [instSingle : MeasurableSingletonClass Ω]
  μ : Measure Ω
  [instProb : IsProbabilityMeasure μ]
  ask : Ω → Rule (Cell n) ℚ
  out : Ω → Transcript (Cell n) ℚ → ℝ
  cap : ∀ A : MatrixInput n, Allowed .binary A →
    ∀ z, queryCount (observe ask R A z) ≤ Q
  success : ∀ A : MatrixInput n, Allowed .binary A →
    (5/6 : ℝ) ≤ μ.real {z | Good A u .value (out z (observe ask R A z))}

attribute [instance] Pilot.instFinite Pilot.instMeas Pilot.instSingle Pilot.instProb

end
end Paper01.GapTightPilot
