import FrontUpperSetup

/-! All choices are determined by the public dimension before seeing a payoff. -/
namespace Paper01.DiagParams
noncomputable section
open BinaryReduction

def L (n : ℕ) : ℝ := Real.log n
def s (n : ℕ) : ℝ := 1 / L n
def coarse (n : ℕ) : ℝ := 1 / Real.sqrt (L n)
def a (n : ℕ) : ℝ := Real.log (L n) / (4 * L n)
def e (n : ℕ) : ℝ := s n / 4
def delta (n : ℕ) : ℝ := e n / 16
def steps (n : ℕ) : ℕ := ⌈321 / Real.sqrt (a n * e n)⌉₊
def intervals (n : ℕ) : ℕ := ⌈2 * coarse n / s n⌉₊
def xi (n : ℕ) : ℝ := 1 / (72 * ((intervals n : ℝ) + 1) * ((steps n : ℝ) + 1))
def d (n : ℕ) : ℕ := FrontQueryRate.draws n (a n) (delta n) (xi n)
def l (n : ℕ) : ℕ := FrontQueryRate.draws n (1/4) (delta n) (xi n)
def k (n : ℕ) : ℕ := DrawCounts.empiricalDraws n (delta n) (xi n)
def finePaid (n : ℕ) : ℕ := FrontTwoBatch.budget n (intervals n+1) (d n) (l n) (k n) (steps n)
def paid (n : ℕ) : ℕ := CrossParameters.Q n (coarse n) + finePaid n
def rounds (n : ℕ) : ℕ := CrossParameters.rounds (coarse n) + 2 * steps n

theorem xi_pos (n : ℕ) : 0 < xi n := by unfold xi; positivity
theorem xi_lt_one (n : ℕ) : xi n < 1 := by
  unfold xi
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith only [Nat.cast_nonneg (α:=ℝ) (intervals n), Nat.cast_nonneg (α:=ℝ) (steps n),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (intervals n)) (Nat.cast_nonneg (α:=ℝ) (steps n))]
theorem error_bound (n : ℕ) :
    ((intervals n : ℝ)+1) * ((steps n : ℝ) * (6 * xi n)) ≤ 1/12 := by
  unfold xi
  have A : 0 < (intervals n : ℝ)+1 := by positivity
  have B : 0 < (steps n : ℝ)+1 := by positivity
  field_simp
  nlinarith only [Nat.cast_nonneg (α:=ℝ) (intervals n),Nat.cast_nonneg (α:=ℝ) (steps n)]

end
end Paper01.DiagParams
