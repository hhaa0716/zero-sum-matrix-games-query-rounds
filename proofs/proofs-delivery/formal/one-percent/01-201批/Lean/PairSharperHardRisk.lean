import PairSharperGeometry
import PairLabelRisk
import PairNoiseRisk

/-! Collision event for the actual capped algorithm on the 99-layer family
at an entry budget of order n^(1+1/990). -/
namespace Paper01.PairSharperHardRisk
open PairSharperScale PairSharperGeometry NearSimulation Adaptive
set_option exponentiation.threshold 11000
set_option maxRecDepth 20000

theorem bad_cap {N : ℕ} (hN : 2≤N) [NeZero (dimension N)] [NeZero (colors N)]
    (ask : Rule (Cell (dimension N)) ℚ) (B : ℕ) :
    ((PairAdaptive.badWorlds 99 (size N) (largeRows N) (smallRows N) ask B (d:=colors N)).card : ℝ) ≤
      (B:ℝ) * (201/((dimension N:ℝ)*(N:ℝ)^5)) *
        Fintype.card (PairBase.World (dimension N) (colors N)) := by
  have sh := shape hN
  have hp : 0 ≤ 198*atom N := by unfold atom; positivity
  have labels := PairAdaptive.label_risk (d:=colors N) sh (largeRows N) (smallRows N) ask B
    (198*atom N) hp (first hN) (ratios hN)
  have noise := PairAdaptive.noise_risk (d:=colors N) sh (largeRows N) ask B
  have count := PairRiskCount.merge _ _ B _ _ labels noise
  simp only [PairShell.sizes_self] at count
  have total := count.trans (mul_le_mul_of_nonneg_left (combined hN) (by positivity))
  unfold PairAdaptive.badWorlds
  convert! total using 1
  · congr!
  · ring

#print axioms bad_cap
end Paper01.PairSharperHardRisk
