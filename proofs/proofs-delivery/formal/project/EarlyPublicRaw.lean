import GroupedEarlyResources
import GroupedPrivateTrial
import DensePairCausal

/-! The early-stop stage on an arbitrary suffix of the same sampled
path used for the probability measure.  The loop selects the outcome and
the stopping count trims the physical batches at the first exit. -/
namespace Paper01.Upper.EarlyPublicRaw
open DenseStage
noncomputable section
variable {n N k : ℕ} [NeZero n]

def pathExec (A : Matrix n) (T H R : ℕ) (v δ : ℝ) (L fuel t : ℕ)
    (st : GroupedPrefix.State n N k) (w : Fin fuel → GroupedKernel.Outcome n H N k) :
    DensePairCausal.Outcome n :=
  let r := GroupedPathQueries.instrument A T H R v δ L fuel t st w
  (GroupedEarlyExit.loop A r.1 T H v δ L fuel t,
    r.2.take (GroupedEarlyExit.issued A r.1 T H v δ L fuel t))

def raw (A : Matrix n) (T H R : ℕ) (v δ : ℝ) (L fuel t : ℕ)
    (st : GroupedPrefix.State n N k) (z : Fin fuel → GroupedPrivateAtom.Seeds) :
    DensePairCausal.Outcome n :=
  pathExec A T H R v δ L fuel t st (UniformTreePath.path (GroupedPrivateTrial.sample A T H R v δ L)
    (fun t st => GroupedTransition.advance A T H R v δ L st t) fuel t st z)

omit [NeZero n] in
theorem path_answer (A : Matrix n) (T H R : ℕ) (v δ : ℝ) (L fuel t : ℕ)
    (st : GroupedPrefix.State n N k) (w : Fin fuel → GroupedKernel.Outcome n H N k) :
    (pathExec A T H R v δ L fuel t st w).1 =
      let leaf := TrialPaths.leaf (fun j st => GroupedTransition.advance A T H R v δ L st j) t st w
      GroupedEarlyExit.loop A leaf T H v δ L fuel t := by
  simp only [pathExec, GroupedPathQueries.instrument_leaf]

end
end Paper01.Upper.EarlyPublicRaw
