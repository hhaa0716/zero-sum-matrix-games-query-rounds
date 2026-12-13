import J5Center
namespace Matched.Center
open Real Filter
noncomputable section
def rK : ℝ := 100 * exp 12000
def wideCut : ℝ := exp (10^6) + 10^16
def relU (n : ℕ) (s : ℝ) := 4 * log n / log (2+n*s^2)
def threshold (n : ℕ) (s : ℝ) := (n:ℝ)/(10^12*rK^2*relU n s)
end
end Matched.Center
