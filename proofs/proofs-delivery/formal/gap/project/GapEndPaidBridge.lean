import GapEndImplemented
import GapEndUniformPhase

/-! Coupling of the concrete row queue and the genuine single-phase
private tape. This is pointwise in every payoff and every uniform. -/
namespace Paper01.GapEndPaidBridge
open GapEndSelect GapEndUniform GapEndPhaseRun GapEndImplemented
open BinaryReduction.FrontTwoBatch
noncomputable section
open scoped Classical
variable {n B : ℕ} [NeZero n]

abbrev addr (A : Board n) (t : ℝ) (g : GapEnd.Hist n) (z : Fin B → Raw) :=
  rows t (GapEnd.rowScore (raw A) g) (fun k => toSeed (z k))

theorem at_slot (A : Board n) (t : ℝ) (T m : ℕ) (g : GapEnd.Hist n) (z : Fin B → Raw)
    (h : Local B n) (i : Fin B) :
    actions (addr A t g z) (oneSlot t (GapEnd.colScore (raw A) g)
      (fun k => raw A (addr A t g z k)) (fun k => toSeed (z k)) (min m (T-g.length)) h i) =
      nextDraw (raw A) t g T m (actions (addr A t g z) h) (z i) := by
  let a := addr A t g z
  have hlen : (actions a h).length = h.length := by simp [actions]
  have hc : (fun j => colInc (fun k => raw A (a k)) h j + GapEnd.colScore (raw A) g j) =
      GapEnd.colScore (raw A) (actions a h ++ g) := by
    funext j
    rw [incCol]
    simp only [GapEnd.colScore,List.map_append,List.sum_append]
  change actions a (oneSlot t _ (fun k => raw A (a k)) _ _ h i) =
    nextDraw (raw A) t g T m (actions a h) (z i)
  simp only [oneSlot,incRow,hc,nextDraw,stopAdvance,hlen]
  by_cases hstop : m ≤ h.length ∨ T ≤ h.length+g.length
  · have hcap : ¬ h.length < min m (T-g.length) := by omega
    simp [hcap,hstop]
  · have hcap : h.length < min m (T-g.length) := by omega
    simp only [hstop,if_false,hcap,true_and,propose,draw,toSeed]
    change actions a (if TightPool.one (TightPool.coinDist (gate t
        (GapEnd.rowScore (raw A) (actions a h) (a i)))) (z i).2.1 = 0 then
      (i,TightPool.one (colDist t (GapEnd.colScore (raw A) (actions a h ++ g))) (z i).2.2)::h
      else h) = advance (actions a h)
        (if TightPool.one (TightPool.coinDist (gate t
        (GapEnd.rowScore (raw A) (actions a h) (a i)))) (z i).2.1 = 0 then
        some (a i,TightPool.one (colDist t (GapEnd.colScore (raw A) (actions a h ++ g)))
          (z i).2.2) else none)
    split <;> rfl

theorem scan_eq (A : Board n) (t : ℝ) (T m : ℕ) (g : GapEnd.Hist n) (z : Fin B → Raw)
    (k : ℕ) (v : Fin k → Fin B) (h : Local B n) :
    let a := addr A t g z
    actions a (scan t (GapEnd.colScore (raw A) g) (fun j => raw A (a j))
      (fun j => toSeed (z j)) (min m (T-g.length)) (List.ofFn v) h) =
      runDraw (raw A) t g T m k (actions a h) (fun j => z (v j)) := by
  induction k generalizing h with
  | zero => simp [scan,runDraw]
  | succ k ih =>
    simp only [List.ofFn_succ,scan,List.foldl_cons,runDraw]
    rw [← at_slot A t T m g z h (v 0)]
    exact ih (fun j => v j.succ) _

theorem phase (A : Board n) (t : ℝ) (T m : ℕ) (g : GapEnd.Hist n) (z : Fin B → Raw) :
    newHist A t T m (fun j => toSeed (z j)) g =
      runDraw (raw A) t g T m B [] z := by
  exact scan_eq A t T m g z B id []

#print axioms phase
end
end Paper01.GapEndPaidBridge


