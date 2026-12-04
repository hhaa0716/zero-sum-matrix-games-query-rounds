import GapEndPaidBridge
import GapEndUniformMany

/-! The chronological finite product tape drives the two paid batches
per phase. The decoder returns the very history to which the endpoint
probability estimates apply, together with its two full score vectors. -/
namespace Paper01.GapEndPaidMany
open GapEndSelect GapEndUniform GapEndImplemented
open BinaryReduction.FrontTwoBatch
noncomputable section
open scoped Classical
variable {n B : ℕ} [NeZero n]

def block (A : Board n) (t : ℝ) (T m : ℕ) (g : GapEnd.Hist n) (u : Fin B → Raw) :=
  newHist A t T m (fun i => toSeed (u i)) g ++ g

def prefixRun (A : Board n) (t : ℝ) (T m : ℕ) (g : GapEnd.Hist n) (u : ℕ → Fin B → Raw) :
    ℕ → GapEnd.Hist n
  | 0 => g
  | r+1 => block A t T m (prefixRun A t T m g u r) (u r)

theorem shift (A : Board n) (t : ℝ) (T m : ℕ) (g : GapEnd.Hist n) (u : ℕ → Fin B → Raw)
    (H : ℕ) :
    prefixRun A t T m g u (H+1) =
    prefixRun A t T m (block A t T m g (u 0)) (fun r => u (r+1)) H := by
  induction H with
  | zero => rfl
  | succ H ih => exact congrArg (fun old => block A t T m old (u (H+1))) ih

theorem replay (A : Board n) (t : ℝ) (T m : ℕ) (g : GapEnd.Hist n) (u : ℕ → Fin B → Raw)
    (H : ℕ) :
    prefixRun A t T m g u H =
      manyDraw (raw A) t T m B H g (fun i => u i.val) := by
  induction H generalizing g u with
  | zero => rfl
  | succ H ih =>
    rw [shift,ih,manyDraw]
    unfold block
    rw [GapEndPaidBridge.phase]
    simp only [Fin.val_zero,Fin.val_succ]

def extend {H : ℕ} (z : Fin H → Fin B → Raw) (r : ℕ) : Fin B → Raw :=
  if hr : r < H then z ⟨r,hr⟩ else fun _ => (0,(0,0))

theorem outer_replay (A : Board n) (t : ℝ) (T m : ℕ) (H : ℕ) (z : Fin H → Fin B → Raw) :
    outer A t T m (fun r i => toSeed (extend z r i)) H =
    manyDraw (raw A) t T m B H [] z := by
  have hu (u : ℕ → Fin B → Raw) (p : ℕ) :
      outer A t T m (fun r i => toSeed (u r i)) p = prefixRun A t T m [] u p := by
    induction p with
    | zero => rfl
    | succ p ih =>
      rw [outer,prefixRun,← ih]
      rfl
  rw [hu,replay]
  congr 1
  funext j
  simp [extend,j.isLt]

abbrev paidKernel (n : ℕ) [NeZero n] (H B m T : ℕ) (t : ℝ) (u : Fin H → Fin B → Raw) :=
  kernel n B m T t (fun r i => toSeed (extend u r i))

theorem actual (A : Board n) (t : ℝ) (T m H : ℕ) (u : Fin H → Fin B → Raw) :
    let K := paidKernel n H B m T t u
    let tr := Adaptive.run (GapEndProtocol.rule K) (fun _ => A) (2*H)
    tr.length = 2*H ∧ Adaptive.queryCount tr ≤ min (n^2) (H*(2*n*B+2*n*m)) ∧
      GapEndProtocol.readout K H tr = truth A (manyDraw (raw A) t T m B H [] u) := by
  simpa only [paidKernel,outer_replay] using
    GapEndImplemented.actual A t T m (fun r i => toSeed (extend u r i)) H

#print axioms actual
end
end Paper01.GapEndPaidMany

