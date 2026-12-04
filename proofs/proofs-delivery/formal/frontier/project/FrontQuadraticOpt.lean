import FrontQuadraticRead
import FrontAllPrecision
import FrontBitRateCore

/-! One exact batch at the quadratic-query endpoint, on both input classes. -/
namespace Paper01.FrontQuadraticOpt
open BinaryReduction.WholeWindow MeasureTheory Filter
noncomputable section

theorem quadratic_budget : FrontBudget.ExponentBudget 1 (fun n : ℕ => (n:ℝ)^2) := by
  intro δ hδ
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [← Real.rpow_two]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
  linarith

theorem family (D : InputClass) (t : Task) {s : ℝ} (hs : 0≤s) :
    Family FrontCoarseZero.law D t s 1 (fun n => (n:ℝ)^2) := by
  intro n hn
  let : NeZero n := ⟨hn.ne'⟩
  exact FrontQuadraticRead.algorithm n D t s hs

/-- The best dimension-independent cap is attained, for each individual
task and for joint output, including at exact precision. -/
theorem rational_least (t : Task) {s : ℝ} (hs : 0≤s) (hs1 : s<1) :
    IsLeast {R : ℕ | FrontRates.Feasible.{0} t 1 s R} 1 := by
  constructor
  · exact ⟨fun _ => Unit, fun _ => inferInstance, FrontCoarseZero.law, fun _ => inferInstance,
      fun n => (n:ℝ)^2, quadratic_budget, family .rational t hs⟩
  · rintro R ⟨Ω, spaces, μ, hp, q, _, run⟩
    let := spaces
    let := hp
    exact FrontAllPrecision.family_positive μ .rational t hs1 R q run

theorem binary_least (t : Task) {s : ℝ} (hs : 0≤s) (hs1 : s<1) :
    IsLeast {R : ℕ | FrontBitRateCore.Feasible.{0} t 1 s R} 1 := by
  constructor
  · exact FrontBitRateCore.restrict (rational_least t hs hs1).1
  · rintro R ⟨Ω, spaces, μ, hp, q, _, run⟩
    let := spaces
    let := hp
    exact FrontAllPrecision.family_positive μ .binary t hs1 R q run

theorem batches_eq_one (t : Task) {s : ℝ} (hs : 0≤s) (hs1 : s<1) :
    FrontBatchOpt.batches t 1 s = 1 := by
  change sInf {R : ℕ | FrontRates.Feasible.{0} t 1 s R} = 1
  exact (rational_least t hs hs1).csInf_eq

#print axioms rational_least
#print axioms binary_least
#print axioms batches_eq_one
end
end Paper01.FrontQuadraticOpt
