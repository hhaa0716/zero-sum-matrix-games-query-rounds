import FrontRatesAll
import FrontInverse

/-! A dimension-uniform square-root batch cap needs a fixed positive
query-exponent surplus, even when the algorithm may change with the precision. -/
namespace Paper01.FrontRates
open BinaryReduction.WholeWindow Filter
open scoped Topology
universe u

/-- The query exponent must exceed the displayed floor as soon as the
precision is below it. The premise is feasibility on all positive dimensions. -/
theorem exponent_floor (t : Task) (a s C : ℝ) (hs : 0<s) (hC : 0<C)
    (small : s < 1/(144*C^2)) (range : max a s ≤ 1/8) (R : ℕ)
    (run : Feasible.{u} t a s R) (batches : (R:ℝ) ≤ C/Real.sqrt s) :
    1/(144*C^2) < a :=
  FrontInverse.necessary_strict hs hC small (uniform_lower_all t a s hs range R run) batches

theorem positive_surplus (t : Task) (a : ℝ → ℝ)
    (possible : SquareRootPossible.{u} t a) :
    ∃ d : ℝ, 0<d ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), d ≤ a s := by
  obtain ⟨C,hC,protocols⟩ := possible
  let d : ℝ := min (1/8) (1/(144*C^2))
  have hd : 0<d := lt_min (by norm_num) (by positivity)
  have d8 : d ≤ 1/8 := min_le_left .. 
  have dC : d ≤ 1/(144*C^2) := min_le_right ..
  refine ⟨d,hd,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hd,protocols] with s hs run
  obtain ⟨R,deadline,good⟩ := run
  by_cases large : 1/8 ≤ a s
  · exact d8.trans large
  · have range : max (a s) s ≤ 1/8 := max_le (le_of_not_ge large) (hs.2.le.trans d8)
    exact dC.trans (exponent_floor t (a s) s C hs.1 hC (hs.2.trans_le dC) range R good deadline).le

/-- Every exponent allowance tending to zero fails the uniform deadline. -/
theorem vanishing_impossible (t : Task) (a : ℝ → ℝ)
    (vanishes : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 0)) :
    ¬ SquareRootPossible.{u} t a := by
  intro possible
  obtain ⟨d,hd,pos⟩ := positive_surplus t a possible
  obtain ⟨s,lb,ub⟩ := (pos.and (vanishes.eventually (gt_mem_nhds hd))).exists
  exact (not_lt_of_ge lb) ub

end Paper01.FrontRates
