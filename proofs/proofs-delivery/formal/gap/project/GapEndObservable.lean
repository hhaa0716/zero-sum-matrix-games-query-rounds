import GapEndRead
import GapEndImplemented

/-! Read the empirical certificate from the stored paid-query state, including
a sound width-one output before the first accepted sample. -/
namespace Paper01.GapEndObservable
open Finset Upper.IntervalSolver
open BinaryReduction.FrontTwoBatch
noncomputable section
variable {n : ℕ} [NeZero n]

def fixedMix (n : ℕ) [NeZero n] : Mix (Fin n) :=
  ⟨Pi.single (0 : Fin n) 1, single_mem_stdSimplex ℝ _⟩

def report (s : GapEndImplemented.State n) : State (Fin n) (Fin n) :=
  if hp : 0 < s.hist.length then
    let i := (univ.exists_min_image s.rScore univ_nonempty).choose
    let j := (univ.exists_max_image s.cScore univ_nonempty).choose
    ⟨s.rScore i/s.hist.length, s.cScore j/s.hist.length,
      TightMWReadout.colMix s.hist hp,TightMWReadout.rowMix s.hist hp⟩
  else initial (fixedMix n) (fixedMix n)

theorem report_truth (A : Board n) (h : GapEnd.Hist n) (hh : 0 < h.length) :
    report (GapEndImplemented.truth A h) =
      GapEndRead.state (GapEndImplemented.raw A) h hh := by
  unfold report
  exact (dif_pos hh).trans rfl

theorem valid (A : Board n) (h : GapEnd.Hist n)
    (hA : ∀ i j, GapEndImplemented.raw A i j ∈ Set.Icc (0:ℝ) 1) :
    sound (GapEndRead.trans (GapEndImplemented.raw A))
      (report (GapEndImplemented.truth A h)) := by
  by_cases hh : 0 < h.length
  · rw [report_truth A h hh]
    exact GapEndRead.valid _ _ _
  · have hz : report (GapEndImplemented.truth A h) = initial (fixedMix n) (fixedMix n) := by
      unfold report
      exact dif_neg hh
    rw [hz]
    exact sound_initial (fun i j => hA j i) _ _

#print axioms valid
end
end Paper01.GapEndObservable



