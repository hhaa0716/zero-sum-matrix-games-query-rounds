import FrontBatchOpt
import FrontPositiveBatch
import FrontCoarseZero

/-! The batch complexity at every precision up to and including one. -/
namespace Paper01.FrontAllPrecision
open BinaryReduction.WholeWindow FrontRates FrontBatchOpt
universe u
noncomputable section

theorem global_lower (t : Task) {a s : ℝ} (ha : 0≤a) (ha1 : a<1) (hs : 0<s) (hs1 : s<1)
    (R : ℕ) (run : Feasible.{u} t a s R) : 1/(24*Real.sqrt (s*max a s)) < (R:ℝ) := by
  by_cases fine : s ≤ 1/8
  · exact FrontGlobalRate.global_lower t ha ha1 hs fine R run
  obtain ⟨Ω, spaces, μ, hp, q, _, family⟩ := run
  let := spaces
  let := hp
  have Rpos := family_positive μ .rational t hs1 R q family
  have r : (1:ℝ) ≤ R := by exact_mod_cast Rpos
  have d : s ≤ Real.sqrt (s*max a s) := (Real.le_sqrt hs.le (mul_nonneg hs.le (ha.trans (le_max_left ..)))).mpr
    (by simpa only [sq] using mul_le_mul_of_nonneg_left (le_max_right a s) hs.le)
  apply lt_of_lt_of_le _ r
  exact (div_lt_iff₀ (show 0<24*Real.sqrt (s*max a s) by linarith)).mpr (by linarith)

/-- The full two-parameter law for every nontrivial precision. -/
theorem optimal_bounds (t : Task) {a s : ℝ} (ha : 0≤a) (ha1 : a<1) (hs : 0<s) (hs1 : s<1) :
    Feasible.{0} t a s (batches t a s) ∧
      1/(24*Real.sqrt (s*max a s)) < (batches t a s : ℝ) ∧
      (batches t a s : ℝ) ≤ 2322/Real.sqrt (s*max a s) := by
  obtain ⟨R,valid,cap⟩ := FrontGlobalRate.global_upper t ha ha1.le hs hs1.le
  have best : Feasible.{0} t a s (batches t a s) :=
    Nat.sInf_mem (s:={R:ℕ | Feasible.{0} t a s R}) ⟨R,valid⟩
  exact ⟨best,global_lower t ha ha1 hs hs1 _ best, (Nat.cast_le.mpr
    (Nat.sInf_le (s:={R:ℕ | Feasible.{0} t a s R}) valid)).trans cap⟩

theorem one_exact (t : Task) (a : ℝ) : batches t a 1 = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (s:={R:ℕ | Feasible.{0} t a 1 R}) (FrontCoarseZero.feasible t a))

end
end Paper01.FrontAllPrecision
