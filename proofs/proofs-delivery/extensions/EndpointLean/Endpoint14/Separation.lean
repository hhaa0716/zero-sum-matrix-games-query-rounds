import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! The separation between the two batch scales is an unbounded factor in
the integer input dimension. These numerical facts use no game hypotheses. -/
namespace Endpoint14.Separation

open Filter

noncomputable def x (n : ℕ) : ℝ := Real.log n
noncomputable def y (n : ℕ) : ℝ := Real.log (x n)

private theorem x_tendsto : Tendsto x atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem y_tendsto : Tendsto y atTop atTop :=
  Real.tendsto_log_atTop.comp x_tendsto

theorem ratio_diverges :
    Tendsto (fun n : ℕ => (x n / Real.sqrt (y n)) / (x n / y n)) atTop atTop := by
  apply (Real.tendsto_sqrt_atTop.comp y_tendsto).congr'
  filter_upwards [x_tendsto.eventually_gt_atTop 0, y_tendsto.eventually_gt_atTop 0] with n hx hy
  have hs := Real.sqrt_pos.mpr hy
  have hs2 := Real.sq_sqrt hy.le
  dsimp only [Function.comp_apply]
  field_simp
  nlinarith

/-- For every requested multiplicative advantage, the two explicit bounds
eventually have that ratio even with arbitrary fixed positive constants. -/
theorem eventual_advantage {a b : ℝ} (ha : 0 < a) (k : ℝ) :
    ∀ᶠ n : ℕ in atTop, k * (b * (x n / y n)) < a * (x n / Real.sqrt (y n)) := by
  filter_upwards [ratio_diverges.eventually_gt_atTop (k*b/a),
      x_tendsto.eventually_gt_atTop 0, y_tendsto.eventually_gt_atTop 0] with n gap hx hy
  have pos : 0 < x n / y n := div_pos hx hy
  have h := (lt_div_iff₀ pos).mp gap
  have h' := mul_lt_mul_of_pos_left h ha
  calc
    _ = a * ((k*b/a) * (x n / y n)) := by field_simp
    _ < _ := h'

end Endpoint14.Separation
