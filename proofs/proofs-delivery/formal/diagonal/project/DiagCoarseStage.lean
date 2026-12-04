import DiagonalCoarse
import DiagParams
import WholeModel

/-! The coarse transcript in the diagonal two-stage protocol. A good coarse
tape localizes the unknown value to a public-width interval, by a single run. -/
namespace Paper01.DiagCoarseStage
open Adaptive PathCollision ValueQueryModel Upper.IntervalSolver
open BinaryReduction MeasureTheory
noncomputable section

abbrev C (n : ℕ) := CrossMain.Seed n (DiagParams.coarse n)

abbrev law (n : ℕ) [NeZero n] := CrossCoins.law n (CrossParameters.m n (DiagParams.coarse n))

private theorem coarse_pos {n : ℕ} (hL : 1 < DiagParams.L n) : 0 < DiagParams.coarse n := by
  unfold DiagParams.coarse
  exact one_div_pos.mpr (Real.sqrt_pos.2 (by linarith))

private theorem coarse_le_one {n : ℕ} (hL : 1 < DiagParams.L n) : DiagParams.coarse n ≤ 1 := by
  unfold DiagParams.coarse
  apply (div_le_iff₀ (Real.sqrt_pos.2 (by linarith : 0 < DiagParams.L n))).2
  simpa using Real.sqrt_le_sqrt hL.le

def rule (n : ℕ) [NeZero n] (hL : 1 < DiagParams.L n) (z : C n) : Rule (Cell n) ℚ :=
  CrossMain.queryRule (coarse_pos hL) z

def out (n : ℕ) [NeZero n] (hL : 1 < DiagParams.L n) (z : C n) (tr : Transcript (Cell n) ℚ) : ℝ :=
  (CrossMain.decoder (coarse_pos hL) z tr).value

theorem actual (n : ℕ) [NeZero n] (hL : 1 < DiagParams.L n)
    (A : MatrixInput n) (ha : WholeWindow.Allowed .rational A) :
    (∀ z : C n, queryCount (observe (rule n hL) (CrossParameters.rounds (DiagParams.coarse n)) A z)
      ≤ CrossParameters.Q n (DiagParams.coarse n)) ∧
    (5/6:ℝ) ≤ (law n).real {z : C n | |out n hL z
      (observe (rule n hL) (CrossParameters.rounds (DiagParams.coarse n)) A z)
      - gameValue (fun i j => (A i j : ℝ))| ≤ DiagParams.coarse n / 2} := by
  obtain ⟨caps,good,_⟩ := DiagonalCoarse.queryRule_correct n (DiagParams.coarse n)
    (coarse_pos hL) (coarse_le_one hL) A ha
  refine ⟨fun z => (caps z).2, good.trans (measureReal_mono ?_)⟩
  intro z hz
  exact hz.1

#print axioms actual
end
end Paper01.DiagCoarseStage
