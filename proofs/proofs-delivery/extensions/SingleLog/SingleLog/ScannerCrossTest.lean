import SingleLog.ScannerSpecialists

/-! The observable wealth-crossing test in the selected rectangle. -/
namespace Paper01.SingleLog.ScannerRawTape
open ScannerSpecialists RectangleRun RoundedTrajectory
noncomputable section

abbrev ScanState (n T : ℕ) := CumulativeScan.State n T (Wealth n T)

def crossTest {n T K m H M : ℕ} (rs cs : Fin m → Fin n) (hm : 0<m) (hT : 1<T)
    (hH : 2^M ≤ H) (η : ℝ) (z : Ballots n T K H M) (B : ℝ) (s : ScanState n T)
    (A : Table n) : Prop :=
  ∃ k ≤ K, B < total (trace rs cs hm hT hH η z s A k)

end
end Paper01.SingleLog.ScannerRawTape
