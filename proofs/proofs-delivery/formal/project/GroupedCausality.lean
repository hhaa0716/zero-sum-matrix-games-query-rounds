import GroupedCoupleStep
import GroupedPathQueries
import DensePairCausal
import GroupedPrivateTrial

/-! A fixed private tape drives the grouped threshold solver. The three
batches are chosen in order. The second can depend on the observed survey;
the last can additionally depend on the observed cover columns. Together
with prefix observability these facts establish history-only causality. -/
namespace Paper01.Upper.GroupedCausality

open Finset DenseStage DensePairCausal DenseStageCausality GroupedReadState
open scoped Classical
noncomputable section

variable {n N k : ℕ} [NeZero n]

/-- Adjoin the three actual batches issued by a single grouped round. -/
def prependRound {H : ℕ} (G : Fin H → Finset (Fin n)) (R : ℕ)
    (w : GroupedKernel.Outcome n H N k) (tail : Outcome n) : Outcome n :=
  prepend (GroupedRoundQueries.survey G R w.1)
    (prepend (GroupedRoundQueries.cover w.2.1)
      (prepend (GroupedRoundQueries.empirical w.2.2.1 w.2.2.2) tail))

def pathExec (A : Matrix n) (T H R : ℕ) (v δ : ℝ) (L fuel t : ℕ)
    (st : GroupedPrefix.State n N k) (w : Fin fuel → GroupedKernel.Outcome n H N k) : Outcome n :=
  let r := GroupedPathQueries.instrument A T H R v δ L fuel t st w
  (GroupedStageAnswer.pathReply A r.1.tape r.1.draws v δ L T, r.2)

def exec (A : Matrix n) (T H R : ℕ) (v δ : ℝ) (L fuel t : ℕ) (st : GroupedPrefix.State n N k)
    (z : Fin fuel → GroupedPrivateAtom.Seeds) : Outcome n :=
  pathExec A T H R v δ L fuel t st (UniformTreePath.path (GroupedPrivateTrial.sample A T H R v δ L)
    (fun t st => GroupedTransition.advance A T H R v δ L st t) fuel t st z)

theorem exec_succ (A : Matrix n) (T H R : ℕ) (v δ : ℝ) (L f t : ℕ)
    (st : GroupedPrefix.State n N k) (z : Fin (f+1) → GroupedPrivateAtom.Seeds) :
    let w := GroupedPrivateTrial.sample A T H R v δ L t st (z 0)
    exec A T H R v δ L (f+1) t st z =
      prependRound (GroupedTransition.groupMap A T H v δ L st t) R w
        (exec A T H R v δ L f (t+1) (GroupedTransition.advance A T H R v δ L st t w)
          (fun i => z i.succ)) := by
  simp only [exec, pathExec, GroupedPathQueries.instrument, UniformTreePath.path, Fin.cons_zero, Fin.cons_succ]
  rfl

omit [NeZero n] in
theorem pathExec_answer (A : Matrix n) (T H R : ℕ) (v δ : ℝ) (L fuel t : ℕ)
    (st : GroupedPrefix.State n N k) (w : Fin fuel → GroupedKernel.Outcome n H N k) :
    (pathExec A T H R v δ L fuel t st w).1 =
      let last := TrialPaths.leaf (fun t st => GroupedTransition.advance A T H R v δ L st t) t st w
      GroupedStageAnswer.pathReply A last.tape last.draws v δ L T := by
  unfold pathExec
  simp only [GroupedPathQueries.instrument_leaf]

theorem exec_eq_instrument (A : Matrix n) (T H R : ℕ) (v δ : ℝ) (L fuel t : ℕ)
    (st : GroupedPrefix.State n N k) (z : Fin fuel → GroupedPrivateAtom.Seeds) :
    let w := UniformTreePath.path (GroupedPrivateTrial.sample A T H R v δ L)
      (fun j h => GroupedTransition.advance A T H R v δ L h j) fuel t st z
    let r := GroupedPathQueries.instrument A T H R v δ L fuel t st w
    exec A T H R v δ L fuel t st z = (GroupedStageAnswer.pathReply A r.1.tape r.1.draws v δ L T, r.2) :=
  rfl

theorem exec_answer (A : Matrix n) (T H R : ℕ) (v δ : ℝ) (L fuel t : ℕ)
    (st : GroupedPrefix.State n N k) (z : Fin fuel → GroupedPrivateAtom.Seeds) :
    (exec A T H R v δ L fuel t st z).1 =
      let last := UniformTree.run (GroupedPrivateTrial.sample A T H R v δ L)
        (fun t st => GroupedTransition.advance A T H R v δ L st t) fuel t st z
      GroupedStageAnswer.pathReply A last.tape last.draws v δ L T := by
  simp only [exec, pathExec_answer, UniformTreePath.leaf_path]

theorem exec_count (A : Matrix n) (T H R : ℕ) (v δ : ℝ) (L fuel t : ℕ)
    (st : GroupedPrefix.State n N k) (z : Fin fuel → GroupedPrivateAtom.Seeds) :
    (exec A T H R v δ L fuel t st z).2.length = 3*fuel :=
  (GroupedPathQueries.instrument_cost A T H R v δ L fuel t st _).1

theorem exec_cost (A : Matrix n) (T H R : ℕ) (v δ : ℝ) (L fuel t : ℕ)
    (st : GroupedPrefix.State n N k) (z : Fin fuel → GroupedPrivateAtom.Seeds) :
    ((exec A T H R v δ L fuel t st z).2.map card).sum ≤ fuel*(n*(H*R+N+2*(k+1))) :=
  (GroupedPathQueries.instrument_cost A T H R v δ L fuel t st _).2

theorem exec_coupled {A A' : Matrix n} (T H R : ℕ) (v δ : ℝ) (L fuel t : ℕ)
    (st : GroupedPrefix.State n N k) (z : Fin fuel → GroupedPrivateAtom.Seeds)
    (endAt : t+fuel = T) (obs : Obs A A' st T v δ L t) :
    Coupled A A' (exec A T H R v δ L fuel t st z) (exec A' T H R v δ L fuel t st z) := by
  induction fuel generalizing t st with
  | zero =>
    have eqt : t = T := by omega
    subst t
    have agree := GroupedReadState.pathReply_eq obs
    change Coupled A A' (GroupedStageAnswer.pathReply A st.tape st.draws v δ L T,[])
      (GroupedStageAnswer.pathReply A' st.tape st.draws v δ L T,[])
    rw [agree]
    exact coupled_refl _
  | succ f ih =>
    let w := GroupedPrivateTrial.sample A T H R v δ L t st (z 0)
    let w' := GroupedPrivateTrial.sample A' T H R v δ L t st (z 0)
    obtain ⟨h₁,more⟩ := GroupedCoupleStep.parts (H:=H) (R:=R) obs (z 0)
    simp only [exec_succ, prependRound, GroupedPrivateTrial.sample]
    rw [←h₁]
    apply cons_coupled
    intro hsurvey
    obtain ⟨h₂,more'⟩ := more hsurvey
    rw [←h₂]
    apply cons_coupled
    intro hcover
    have h₃ : w = w' := more' hcover
    change Coupled A A'
      (prepend (GroupedRoundQueries.empirical w.2.2.1 w.2.2.2)
        (exec A T H R v δ L f (t+1) (GroupedTransition.advance A T H R v δ L st t w) _))
      (prepend (GroupedRoundQueries.empirical w'.2.2.1 w'.2.2.2)
        (exec A' T H R v δ L f (t+1) (GroupedTransition.advance A' T H R v δ L st t w') _))
    rw [←h₃]
    apply cons_coupled
    intro hemp
    have old := GroupedReadState.advance_eq (R:=R) obs w
    have next := GroupedReadState.extend_obs obs (by omega : t < T) w hsurvey hcover hemp
    rw [←old]
    exact ih (t+1) _ (fun i => z i.succ) (by omega) next

theorem stage_next (A A' : Matrix n) (T H R : ℕ) (v δ : ℝ) (L : ℕ)
    (st : GroupedPrefix.State n N k) (z : Fin T → GroupedPrivateAtom.Seeds) (p : ℕ)
    (obs : ReadAgree A A' ((exec A T H R v δ L T 0 st z).2.take p)) :
    (exec A T H R v δ L T 0 st z).2.take (p+1) = (exec A' T H R v δ L T 0 st z).2.take (p+1) :=
  (exec_coupled T H R v δ L T 0 st z (Nat.zero_add T) (obs_zero ..)).next p obs

theorem stage_same (A A' : Matrix n) (T H R : ℕ) (v δ : ℝ) (L : ℕ)
    (st : GroupedPrefix.State n N k) (z : Fin T → GroupedPrivateAtom.Seeds)
    (obs : ReadAgree A A' (exec A T H R v δ L T 0 st z).2) :
    exec A T H R v δ L T 0 st z = exec A' T H R v δ L T 0 st z :=
  (exec_coupled T H R v δ L T 0 st z (Nat.zero_add T) (obs_zero ..)).all obs

#print axioms stage_next
#print axioms stage_same
#print axioms exec_cost
end
end Paper01.Upper.GroupedCausality
