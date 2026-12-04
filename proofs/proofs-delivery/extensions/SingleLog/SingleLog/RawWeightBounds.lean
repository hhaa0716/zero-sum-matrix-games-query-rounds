import Mathlib.Tactic

/-! Uniform ticket capacity and weight ranges for every possible specialist
trajectory, including trajectories that have exceeded the potential budget. -/
namespace Paper01.SingleLog.RawWeightBounds

theorem step_range {t : ℕ} {w η g : ℝ}
    (hw : 1/(2:ℝ)^t ≤ w ∧ w ≤ (2:ℝ)^t)
    (hη : 0 ≤ η ∧ η ≤ 1/2) (hg : -1 ≤ g ∧ g ≤ 1) :
    1/(2:ℝ)^(t+1) ≤ w*(1+η*g) ∧ w*(1+η*g) ≤ (2:ℝ)^(t+1) := by
  have lo := mul_le_mul_of_nonneg_left hg.1 hη.1
  have hi := mul_le_mul_of_nonneg_left hg.2 hη.1
  have flow : (1:ℝ)/2 ≤ 1+η*g := by linarith [hη.2]
  have fhigh : 1+η*g ≤ 2 := by linarith [hη.2]
  have w0 : 0 ≤ w := (by positivity : 0 ≤ 1/(2:ℝ)^t).trans hw.1
  constructor
  · calc
      1/(2:ℝ)^(t+1) = (1/(2:ℝ)^t) * (1/2) := by
        rw [pow_succ, ← div_div]
        ring
      _ ≤ w * (1+η*g) := mul_le_mul hw.1 flow (by norm_num) w0
  · calc
      w*(1+η*g) ≤ w*2 := mul_le_mul_of_nonneg_left fhigh w0
      _ ≤ (2:ℝ)^t * 2 := mul_le_mul_of_nonneg_right hw.2 (by norm_num)
      _ = _ := (pow_succ _ _).symm

theorem weaken_range {t M : ℕ} {w : ℝ} (ht : t ≤ M)
    (hw : 1/(2:ℝ)^t ≤ w ∧ w ≤ (2:ℝ)^t) :
    1/(2:ℝ)^M ≤ w ∧ w ≤ (2:ℝ)^M := by
  have hp : (2:ℝ)^t ≤ 2^M := pow_le_pow_right₀ (by norm_num) ht
  exact ⟨(one_div_le_one_div_of_le (by positivity) hp).trans hw.1, hw.2.trans hp⟩

/-- Actions, masks and gains may vary arbitrarily along a single tape. The
statement also applies to sleeping specialists by assigning zero gain. -/
theorem trajectory_range {I : Type*} (w g : ℕ → I → ℝ) (η : ℝ)
    (hη : 0 ≤ η ∧ η ≤ 1/2) (M : ℕ) (initial : ∀ i, w 0 i = 1)
    (gain : ∀ t < M, ∀ i, -1 ≤ g t i ∧ g t i ≤ 1)
    (update : ∀ t < M, ∀ i, w (t+1) i = w t i * (1 + η * g t i))
    (t : ℕ) (ht : t ≤ M) (i : I) :
    1/(2:ℝ)^t ≤ w t i ∧ w t i ≤ (2:ℝ)^t := by
  induction t with
  | zero => simp [initial]
  | succ t ih =>
    have hlt : t < M := by omega
    rw [update t hlt i]
    exact step_range (ih hlt.le) hη (gain t hlt i)

#print axioms trajectory_range
#print axioms weaken_range
end Paper01.SingleLog.RawWeightBounds
