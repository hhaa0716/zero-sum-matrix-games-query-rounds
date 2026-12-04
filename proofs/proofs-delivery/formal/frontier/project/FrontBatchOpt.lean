import FrontGlobalRate
import FrontPowerCurve

/-! Optimal numbers of payoff-query batches for arbitrary rational games.
A feasible cap must work in every positive dimension at the chosen parameters.
The arbitrary-coin lower bound is available in any universe in global_lower. -/
namespace Paper01.FrontBatchOpt
open BinaryReduction.WholeWindow FrontRates
noncomputable section

def batches (t : Task) (a s : ℝ) : ℕ := sInf {R : ℕ | Feasible.{0} t a s R}

/-- Both comparison constants are independent of the precision and the
allowed exponent. The optimal batch count itself is attained. -/
theorem bounds (t : Task) {a s : ℝ} (ha : 0≤a) (ha1 : a<1) (hs : 0<s) (hs8 : s≤1/8) :
    Feasible.{0} t a s (batches t a s) ∧
    1/(24*Real.sqrt (s*max a s)) < (batches t a s : ℝ) ∧
    (batches t a s : ℝ) ≤ 2322/Real.sqrt (s*max a s) := by
  obtain ⟨R,valid,cap⟩ := FrontGlobalRate.global_upper t ha ha1.le hs (by linarith)
  have best : Feasible.{0} t a s (batches t a s) :=
    Nat.sInf_mem (s:={R : ℕ | Feasible.{0} t a s R}) ⟨R,valid⟩
  have le : batches t a s ≤ R := Nat.sInf_le (s:={R : ℕ | Feasible.{0} t a s R}) valid
  exact ⟨best,FrontGlobalRate.global_lower t ha ha1 hs hs8 _ best,(Nat.cast_le.mpr le).trans cap⟩

/-- If the exponent allowance is s^γ, the optimal latency exponent is
(1 + min γ 1)/2, with the same uniform constants as in the main theorem. -/
theorem power_curve (t : Task) {s γ : ℝ} (hs : 0<s) (hs8 : s≤1/8) (hγ : 0<γ) :
    s ^ (-((1+min γ 1)/2)) / 24 < (batches t (s^γ) s : ℝ) ∧
    (batches t (s^γ) s : ℝ) ≤ 2322 * s ^ (-((1+min γ 1)/2)) := by
  have limit : s < 1 := by linarith
  have premium := Real.rpow_lt_one hs.le limit hγ
  obtain ⟨_,lo,hi⟩ := bounds t (Real.rpow_nonneg hs.le _) premium hs hs8
  rw [← FrontPowerCurve.multiplier hs limit.le γ]
  constructor
  · convert lo using 1
    ring
  · convert hi using 1
    ring

#print axioms bounds
#print axioms power_curve
end
end Paper01.FrontBatchOpt
