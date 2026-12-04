import FrontGridRate
import FrontQueryRate

/-! Fixed precision and confidence for all threshold trials in parallel. -/
namespace Paper01.FrontUpperParameters
noncomputable section

def gridSize (s : ℝ) : ℕ := FrontGridRate.intervals s + 1
def steps (a s : ℝ) : ℕ := FrontTwoRate.inner a (s/4)
def delta (s : ℝ) : ℝ := (s/4)/16
def xi (a s : ℝ) : ℝ :=
  1 / (18 * ((gridSize s : ℝ)+1) * ((steps a s : ℝ)+1))

theorem xi_pos (a s : ℝ) : 0 < xi a s := by unfold xi; positivity

theorem xi_lt_one (a s : ℝ) : xi a s < 1 := by
  unfold xi
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith only [Nat.cast_nonneg (α:=ℝ) (gridSize s), Nat.cast_nonneg (α:=ℝ) (steps a s),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (gridSize s)) (Nat.cast_nonneg (α:=ℝ) (steps a s))]

theorem failure_le (a s : ℝ) :
    6*(gridSize s : ℝ)*(steps a s : ℝ)*xi a s ≤ 1/3 := by
  unfold xi
  rw [mul_one_div]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [Nat.cast_nonneg (α:=ℝ) (gridSize s), Nat.cast_nonneg (α:=ℝ) (steps a s)]

theorem success_ge (a s : ℝ) :
    2/3 ≤ 1-6*(gridSize s : ℝ)*(steps a s : ℝ)*xi a s := by linarith [failure_le a s]

theorem delta_pos {s : ℝ} (hs : 0 < s) : 0 < delta s := by unfold delta; positivity

theorem components {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    0 < FrontTwoRate.small a (s/4) ∧ 0 < FrontTwoRate.large a (s/4) ∧
    6*delta s+4*FrontTwoRate.small a (s/4)*FrontTwoRate.large a (s/4) < 2*(s/4) := by
  obtain ⟨h1,h2,h3⟩ := FrontTwoRate.thresholds ha (show 0<s/4 by positivity)
  refine ⟨h1,h2,?_⟩
  dsimp [delta]
  nlinarith only [h3,hs]

theorem draws_pos (n : ℕ) (b d q : ℝ) : 0 < FrontQueryRate.draws n b d q :=
  Nat.zero_lt_succ _

theorem empirical_pos (n : ℕ) [NeZero n] {d q : ℝ} (hd : 0<d) (hq : 0<q) (hq1 : q<1) :
    0 < DrawCounts.empiricalDraws n d q :=
  (DrawCounts.positive_draws (k:=1) (NeZero.pos n) (by norm_num : (0:ℝ)<1) hd
    (by norm_num : (0:ℝ)<1) hq hq1).2.2

end
end Paper01.FrontUpperParameters
