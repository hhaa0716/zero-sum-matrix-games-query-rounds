import FrontBitRates
import FrontAllPrecision

/-! The integer optimum for every nontrivial accuracy on binary boards. -/
namespace Paper01.FrontBitRates
open BinaryReduction.WholeWindow FrontBitRateCore MeasureTheory
universe u
noncomputable section

theorem all_precision_lower (t : Task) {a s : ℝ} (ha : 0≤a) (ha1 : a<1) (hs : 0<s)
    (hs1 : s<1) (R : ℕ) (run : Feasible.{u} t a s R) :
    1/(24*Real.sqrt (s*max a s)) < (R:ℝ) := by
  by_cases fine : s≤1/8
  · exact global_lower t ha1 hs fine R run
  obtain ⟨Ω,spaces,μ,hp,q,_,family⟩ := run
  let := spaces
  let := hp
  have r : (1:ℝ) ≤ R := by exact_mod_cast FrontAllPrecision.family_positive μ .binary t hs1 R q family
  have root : s ≤ Real.sqrt (s*max a s) :=
    (Real.le_sqrt hs.le (mul_nonneg hs.le (ha.trans (le_max_left ..)))).mpr
      (by simpa only [sq] using mul_le_mul_of_nonneg_left (le_max_right a s) hs.le)
  apply lt_of_lt_of_le _ r
  exact (div_lt_iff₀ (show 0<24*Real.sqrt (s*max a s) by linarith)).mpr (by linarith)

/-- The integer minimum at fixed precision and surplus can differ across tasks.
Both constants are uniform over all subquadratic premia and nontrivial precisions. -/
theorem optimal_window (t : Task) {a s : ℝ} (ha : 0≤a) (ha1 : a<1) (hs : 0<s) (hs1 : s<1) :
    ∃ R : ℕ, IsLeast {b | Feasible.{0} t a s b} R ∧
      1/(24*Real.sqrt (s*max a s)) < (R:ℝ) ∧ (R:ℝ) ≤ 2322/Real.sqrt (s*max a s) := by
  obtain ⟨B,run,cap⟩ := global_upper t ha ha1.le hs hs1.le
  let F := {b | Feasible.{0} t a s b}
  have least : IsLeast F (sInf F) := ⟨Nat.sInf_mem ⟨B,run⟩,fun _ h => Nat.sInf_le h⟩
  refine ⟨_,least,all_precision_lower t ha ha1 hs hs1 _ least.1,?_⟩
  exact (Nat.cast_le.mpr (least.2 run)).trans cap

#print axioms optimal_window
end
end Paper01.FrontBitRates

