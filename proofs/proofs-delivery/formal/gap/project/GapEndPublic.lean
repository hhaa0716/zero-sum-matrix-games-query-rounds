import GapEndRead
import GapEndTerminal
import GapEndRates

/-! The value promise controls the deterministic weight drift on every
incomplete history, and yields a verifiable certificate on every completed
history whose product potential is small. The argument works over reals. -/
namespace Paper01.GapEndPublic
open GapEnd GapEndRead GapEndRates Upper.IntervalSolver Upper.ZeroError
noncomputable section
variable {n : ℕ} [NeZero n]

theorem step_range {d : ℝ} (hd : 1 ≤ d) : 0 ≤ t d ∧ t d < 1 := by
  have dp : 0<d := by linarith
  unfold t
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity)).2
    linarith

theorem prefix_drift (A : Board n) {d : ℝ} (hx : 1 ≤ Real.log n) (hd : 1 ≤ d)
    (hv : gameValue (trans A) ≤ d/Real.log n)
    (h : Hist n) (hs : h.length < steps (Real.log n) d) :
    Real.log (ws A (t d) []) - Real.log (ws A (t d) h) ≤ drift (Real.log n) d := by
  have hlen : (h.length:ℝ) ≤ (steps (Real.log n) d:ℝ) := by exact_mod_cast hs.le
  have xpo : 0 < Real.log n := by linarith
  have dpo : 0 < d := by linarith
  exact weight_drift A h (step_range hd).1 (step_range hd).2 (least A h)
    ((raw_minimum A h).trans <|
      (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)).trans <|
      mul_le_mul_of_nonneg_right hlen (by positivity))

theorem final_width (A : Board n) {d : ℝ} (hx : 1 ≤ Real.log n) (hd : 1 ≤ d)
    (hv : gameValue (trans A) ≤ d/Real.log n) (h : Hist n)
    (hlen : steps (Real.log n) d ≤ h.length)
    (hp : phi A (t d) h ≤ 12*(n:ℝ)^2) :
    ∃ hpos : 0 < h.length,
      (state A h hpos).hi-(state A h hpos).lo ≤ 1/Real.log n := by
  have dp : 0<d := by linarith
  have xp : 0<Real.log n := by linarith
  have xx : 2048*d*(Real.log n)^2 ≤ (h.length:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hlen)
  have pos : 0<h.length := by
    exact_mod_cast (lt_of_lt_of_le (show 0<2048*d*(Real.log n)^2 by positivity) xx)
  refine ⟨pos,?_⟩
  exact terminal A h (least A h) (greatest A h) hx hd hv xx rfl (lower_value A h pos) hp

theorem certified (A : Board n) {d : ℝ} (hx : 1 ≤ Real.log n) (hd : 1 ≤ d)
    (hv : gameValue (trans A) ≤ d/Real.log n) (h : Hist n)
    (hlen : steps (Real.log n) d ≤ h.length)
    (hp : phi A (t d) h ≤ 12*(n:ℝ)^2) :
    ∃ hpos : 0 < h.length, fullGap (trans A) (state A h hpos).row (state A h hpos).col ≤
      1/Real.log n ∧ |midpoint (state A h hpos)-gameValue (trans A)| ≤ (1/Real.log n)/2 := by
  obtain ⟨hpos,w⟩ := final_width A hx hd hv h hlen hp
  exact ⟨hpos,observable A h hpos w⟩

#print axioms prefix_drift
#print axioms certified
end
end Paper01.GapEndPublic
