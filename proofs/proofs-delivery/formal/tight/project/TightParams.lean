import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Public parameters for the cross-rectangle simulation of binary MW.
The square of the candidate count only pays for a local rectangle. -/
namespace Paper01.TightParams
noncomputable section

def x (n : ℕ) : ℝ := Real.log n
def s (n : ℕ) : ℝ := 1 / x n
def eta (n : ℕ) : ℝ := s n / 8
def width (n : ℕ) : ℕ := ⌈(x n)^2⌉₊
def blocks (n : ℕ) : ℕ := ⌈1024 * x n⌉₊
def steps (n : ℕ) : ℕ := blocks n * width n
def envelope (n : ℕ) : ℝ := (1 + eta n)^width n
def draws (n : ℕ) : ℕ := ⌈48 * (steps n : ℝ) * envelope n⌉₊
def rounds (n : ℕ) : ℕ := 2 * blocks n
def paid (n : ℕ) : ℕ :=
  blocks n * ((width n * draws n)^2 + 2*n*width n)

end
end Paper01.TightParams
