import SingleLog.ScannerPrefixAccum
import SingleLog.ScannerCrossTest
import SingleLog.SpecialistRates

/-! A quiet physical tape supplies the exact path hypothesis needed by the
joint query decoder, using the manuscript's rounded numerical parameters. -/
namespace Paper01.SingleLog.ScannerQuietBounds
open RectangleRun CumulativeScan ScannerSpecialists ScannerMicroGain ScannerRawTape
open Parameters SpecialistRates ScanDecoder
noncomputable section
variable {n T K m M H : ℕ}

theorem quiet_endpoints (rs cs : Fin m → Fin n) (hm : 0<m) (hT : 1<T) (hH : 2^M≤H)
    (η : ℝ) (z : Ballots n T K H M) (A : Table n) (B : ℝ)
    (quiet : ¬ (scanner rs cs hm hT hH η z).algorithm.triggered
      (crossTest rs cs hm hT hH η z B) A (T-1)) :
    ∀ k ≤ T, RoundedTrajectory.total ((scanner rs cs hm hT hH η z).algorithm.stage A k).memory ≤ B := by
  intro k hk
  apply le_of_not_gt
  intro h
  cases k with
  | zero => exact quiet ⟨0, Nat.zero_le _, 0, Nat.zero_le _, h⟩
  | succ k => exact quiet ⟨k, by omega, K, le_rfl, h⟩

/-- Simultaneous path certificate at the original precision for the same
raw scanner, the same ballot orders, and the same observed overflow test. -/
theorem certificate (rs cs : Fin m → Fin n) (hn : 0<n) (hm : 0<m) (hT : 1<T)
    (hH : 2^M≤H) (s : ℝ) (hδ : 0 < excess s T) (hδ₂ : excess s T ≤ 2)
    (z : Ballots n T (samples n T (excess s T)) H M) (A : Table n) (hA : ∀ c, 0≤A c ∧ A c≤1)
    (quiet : ¬ (scanner rs cs hm hT hH (rate T (excess s T)) z).algorithm.triggered
      (crossTest rs cs hm hT hH (rate T (excess s T)) z (threshold n T)) A (T-1)) :
    ∃ R, 0 ≤ R ∧ PathBounds (scanner rs cs hm hT hH (rate T (excess s T)) z) A R ∧
      1+4*R ≤ s*((T:ℝ)-1) := by
  obtain ⟨nonneg, small⟩ := regret_bounds hn hT hδ hδ₂
  refine ⟨regret n T (excess s T), nonneg, ?_, ?_⟩
  · apply ScannerPrefixAccum.pathBounds rs cs hm hT (samples_pos hn hT hδ) hH _
      (rate_bounds hT hδ hδ₂) z A hA _
    exact quiet_endpoints rs cs hm hT hH _ z A _ quiet
  · change regret n T (excess s T) ≤ (s*((T:ℝ)-1)-1)/4 at small
    linarith only [small]

#print axioms certificate
end
end Paper01.SingleLog.ScannerQuietBounds
