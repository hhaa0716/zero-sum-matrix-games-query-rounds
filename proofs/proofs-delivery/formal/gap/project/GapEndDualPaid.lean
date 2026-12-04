import GapEndDual
import GapEndPaidMany
import GapEndObservable

/-! Simultaneously acquire the two endpoint histories with one paid
entry-query rule on the original board. The private tapes may be identical:
only the marginal success law for the promised side is needed. -/
namespace Paper01.GapEndDualPaid
open BinaryReduction.FrontTwoBatch GapEndImplemented GapEndUniform
noncomputable section
variable {n B : ℕ} [NeZero n]

def policy (n : ℕ) [NeZero n] (H B m T : ℕ) (t : ℝ) (u : Fin H → Fin B → Raw) :=
  let K := GapEndPaidMany.paidKernel n H B m T t u
  GapEndDual.policy K K

def history (A : Board n) (t : ℝ) (T m H : ℕ) (u : Fin H → Fin B → Raw) :=
  manyDraw (raw A) t T m B H [] u

theorem actual (A : Board n) (t : ℝ) (T m H : ℕ) (u : Fin H → Fin B → Raw) :
    let P := policy n H B m T t u
    let tr := Adaptive.run (ask P) (fun _ => A) (2*H)
    tr.length = 2*H ∧ Adaptive.queryCount tr ≤ min (n^2) (H*(2*n*B+2*n*m)) ∧
      decode P H tr =
        (truth (GapEndDual.low A) (history (GapEndDual.low A) t T m H u),
         truth (GapEndDual.high A) (history (GapEndDual.high A) t T m H u)) := by
  let K := GapEndPaidMany.paidKernel n H B m T t u
  simpa only [policy,K,GapEndPaidMany.paidKernel,iterate,GapEndPaidMany.outer_replay,history] using
    GapEndDual.actual K K A H

def readout (H B m T : ℕ) (t : ℝ) (u : Fin H → Fin B → Raw)
    (tr : Adaptive.Transcript (Cell n) ℚ) :=
  let out := decode (policy n H B m T t u) H tr
  (GapEndObservable.report out.1,GapEndObservable.report out.2)

theorem outputs (A : Board n) (t : ℝ) (T m H : ℕ) (u : Fin H → Fin B → Raw) :
    let tr := Adaptive.run (ask (policy n H B m T t u)) (fun _ => A) (2*H)
    readout H B m T t u tr =
      (GapEndObservable.report
        (truth (GapEndDual.low A) (history (GapEndDual.low A) t T m H u)),
       GapEndObservable.report
        (truth (GapEndDual.high A) (history (GapEndDual.high A) t T m H u))) := by
  simp only [readout,(actual A t T m H u).2.2]

#print axioms actual
#print axioms outputs
end
end Paper01.GapEndDualPaid
