import GridFirst
import FrontUpperBroad
import FrontBitAllPrecision
import FrontAllPrecision

namespace Unified
open Paper01 BinaryReduction MeasureTheory WholeWindow Filter
open scoped Topology
noncomputable section

variable {a s : ℝ}

theorem curveLower (D : InputClass) (t : WholeWindow.Task) (ha : 0 ≤ a) (ha1 : a < 1)
    (hs : 0 < s) (hs1 : s < 1) {R : ℕ} (run : Feasible D t a s R) :
    1/(24*Real.sqrt (s*max a s)) < (R:ℝ) := by
  obtain ⟨q,budget,works⟩ := run
  obtain ⟨Ω,spaces,μ,hp,family⟩ := original works
  cases D with
  | rational => exact FrontAllPrecision.global_lower.{0} t ha ha1 hs hs1 R ⟨Ω,spaces,μ,hp,q,budget,family⟩
  | binary => exact FrontBitRates.all_precision_lower.{0} t ha ha1 hs hs1 R ⟨Ω,spaces,μ,hp,q,budget,family⟩

theorem curveUpper (D : InputClass) (t : WholeWindow.Task) (ha : 0 ≤ a) (ha1 : a < 1)
    (hs : 0 < s) (hs1 : s < 1) :
    ∃ R : ℕ, (R:ℝ) ≤ 2322/Real.sqrt (s*max a s) ∧ PathFeasible D t a s R := by
  by_cases low : a ≤ s
  · refine ⟨_,?_,(standard D t hs hs1).weaken ha⟩
    rw [max_eq_right low, Real.sqrt_mul_self hs.le]
    push_cast
    have bound := (Nat.ceil_lt_add_one (show 0 ≤ 1/s by positivity)).le
    have one : (1/s)*s = 1 := div_mul_cancel₀ 1 hs.ne'
    apply (le_div_iff₀ hs).mpr
    nlinarith only [mul_le_mul_of_nonneg_right bound hs.le, one, hs1]
  have hp := hs.trans (lt_of_not_ge low)
  by_cases mid : a ≤ 1/8
  · refine ⟨_,?_,grid D t hp (by linarith) hs⟩
    rw [max_eq_left (le_of_not_ge low), mul_comm s a]
    exact (FrontGridRate.rounds_le hp ha1.le hs hs1.le).trans
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  obtain ⟨q,budget,works⟩ := grid D t (a:=1/8) (by norm_num) (by norm_num) hs
  refine ⟨_,?_,q,?_,works⟩
  · have hlo : 0 < max a s := hs.trans_le (le_max_right ..)
    have hhi : max a s ≤ 1 := max_le ha1.le hs1.le
    apply (FrontUpperBroad.rounds_le s hs hs1.le).trans
    apply div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (mul_pos hs hlo))
    apply Real.sqrt_le_sqrt
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hhi hs.le
  · intro δ hδ
    have scaled := budget (a-1/8+δ) (by linarith)
    simpa only [show (1:ℝ)+1/8+(a-1/8+δ)=1+a+δ by ring] using scaled

/-- Fixed-exponent round complexity, all three original tasks, both domains.
The extra lower bound with a public promise is a separate claim. -/
theorem curve (D : InputClass) (t : WholeWindow.Task) (ha : 0 ≤ a) (ha1 : a < 1)
    (hs : 0 < s) (hs1 : s < 1) :
    IsLeast {R | Feasible D t a s R} (best D t a s) ∧
    1/(24*Real.sqrt (s*max a s)) < (best D t a s:ℝ) ∧
    (best D t a s:ℝ) ≤ 2322/Real.sqrt (s*max a s) := by
  have h := least D t hs hs1 ha
  obtain ⟨R,hi,run⟩ := curveUpper D t ha ha1 hs hs1
  exact ⟨h,curveLower D t ha ha1 hs hs1 h.1,(Nat.cast_le.mpr (h.2 run.forget)).trans hi⟩

theorem thin (hs : 0 < s) (hs1 : s < 1) (ha : a ≤ s) : a < 1/(depth s:ℝ) := by
  obtain ⟨hp,hsep,_⟩ := ceil_data hs hs1
  apply ha.trans_lt
  exact (lt_div_iff₀ (by positivity : 0 < (depth s:ℝ))).mpr (by rwa [mul_comm])

theorem uniform (D : InputClass) (t : WholeWindow.Task) (f : ℝ → ℝ)
    (h : ∀ s : ℝ, 0 < s → s < 1 → 0 ≤ f s ∧ f s ≤ s) :
    Tendsto (fun s : ℝ => s * (best D t (f s) s : ℝ)) (𝓝[>] 0) (𝓝 2) := by
  apply coefficient
  intro x hx hx4
  have hx1 : x < 1 := by linarith
  exact ⟨(h x hx hx1).1,thin hx hx1 (h x hx hx1).2⟩

#print axioms curve
#print axioms uniform
end
end Unified

