import FrontUpperParameters
import FrontHistPolicy
import FrontRoundRandom
import FrontFeasible

/-! Fixed tape, actual integer draw counts, and headroom for all dimensions.
The same tape law is valid even when different grid coordinates share it. -/
namespace Paper01.FrontUpperSetup
open FrontUpperParameters BinaryReduction MeasureTheory
noncomputable section

abbrev Tape (a s : ℝ) := Fin (steps a s) → FrontRoundRandom.Seeds
def law (a s : ℝ) : Measure (Tape a s) :=
  Measure.pi (fun _ : Fin (steps a s) => FrontRoundRandom.seedLaw)
instance (a s : ℝ) : IsProbabilityMeasure (law a s) := by unfold law; infer_instance

def d (n : ℕ) (a s : ℝ) : ℕ := FrontQueryRate.draws n a (delta s) (xi a s)
def l (n : ℕ) (a s : ℝ) : ℕ := FrontQueryRate.draws n (1/2) (delta s) (xi a s)
def k (n : ℕ) (a s : ℝ) : ℕ := DrawCounts.empiricalDraws n (delta s) (xi a s)

def params (n : ℕ) [NeZero n] (a s : ℝ) (ha : 0<a) (hs : 0<s) :
    FrontHistPolicy.Params (d n a s) (k n a s) where
  e := s/4
  bs := FrontTwoRate.small a (s/4)
  bl := FrontTwoRate.large a (s/4)
  hsmall := draws_pos ..
  hemp := empirical_pos n (delta_pos hs) (xi_pos a s) (xi_lt_one a s)
  hs := (components ha hs).1.le
  hl := (components ha hs).2.1.le

def paid (n : ℕ) (a s : ℝ) : ℕ :=
  FrontTwoBatch.budget n (gridSize s) (d n a s) (l n a s) (k n a s) (steps a s)

theorem paid_le_square (n : ℕ) (a s : ℝ) : paid n a s ≤ n^2 := min_le_left ..

theorem paid_le (n : ℕ) (a s : ℝ) : paid n a s ≤
    FrontQueryRate.queryCap n (steps a s) (gridSize s) a (delta s) (xi a s) := by
  apply (min_le_right ..).trans
  dsimp only [d,l,k,FrontQueryRate.queryCap]
  exact le_of_eq (by ring)

theorem paid_rate {a s : ℝ} (ha : 0≤a) (ha1 : a≤1) (hs : 0<s) :
    FrontBudget.ExponentBudget a (fun n => (paid n a s : ℝ)) := by
  intro η hη
  filter_upwards [FrontQueryRate.capped_budget (steps a s) (gridSize s) ha ha1 (delta_pos hs)
    (ξ:=xi a s) η hη] with n hn
  exact le_trans (by exact_mod_cast paid_le n a s) hn

/-- The tape is dimension-independent. Each rule and its output must be
fixed before the matrix is quantified inside `HasAlgorithm`. -/
theorem of_algorithm (t : WholeWindow.Task) (a s : ℝ) (ha : 0≤a) (ha1 : a≤1) (hs : 0<s)
    (run : ∀ n [NeZero n], WholeWindow.HasAlgorithm (n:=n) (law a s) .rational t s
      (FrontGridRate.rounds a s) (paid n a s)) :
    FrontRates.Feasible.{0} t a s (FrontGridRate.rounds a s) := by
  refine ⟨fun _ => Tape a s, fun _ => inferInstance, fun _ => law a s, fun _ => inferInstance,
    fun n => (paid n a s:ℝ), paid_rate ha ha1 hs, ?_⟩
  intro n hn
  let : NeZero n := ⟨hn.ne'⟩
  exact run n

end
end Paper01.FrontUpperSetup
