import PairLabelRisk
import PairNoiseRisk
import GuardGeometryScale

/-! Collision count for the actual capped adaptive execution on the cofinal
family of binary matrices. The simulator's exceptional worlds are shared
between the two terminal bits. -/
namespace Paper01.PairCoupled
open PairScale NearSimulation Adaptive

theorem bad_cap {N : ℕ} (hN : 2 ≤ N) [NeZero (n N)] [NeZero (d N)]
    (ask : Rule (Cell (n N)) ℚ) (B : ℕ) :
    ((PairAdaptive.badWorlds 99 (t N) (m N) (g N) ask B (d:=d N)).card : ℝ) ≤
      (B : ℝ) * envelope N * Fintype.card (PairBase.World (n N) (d N)) := by
  have shape := GuardGeometryScale.shape hN
  have hp : 0 ≤ 198 * atom N := by unfold atom; positivity
  have labels := PairAdaptive.label_risk (d:=d N) shape (m N) (g N) ask B (198 * atom N)
    hp (GuardGeometryScale.first hN) (fun a ha => PairScale.shell hN ha)
  have noise := PairAdaptive.noise_risk (d:=d N) shape (m N) ask B
  have combined := PairRiskCount.merge _ _ B _ _ labels noise
  have rates := GuardGeometryScale.combined hN
  simp only [PairShell.sizes_self] at rates combined
  have total := combined.trans (mul_le_mul_of_nonneg_left rates (by positivity))
  unfold PairAdaptive.badWorlds
  convert! total using 1
  · congr!
  · ring

#print axioms bad_cap
end Paper01.PairCoupled
