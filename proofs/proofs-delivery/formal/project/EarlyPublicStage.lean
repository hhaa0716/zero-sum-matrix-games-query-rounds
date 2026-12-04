import EarlyPublicPlan
import EarlyPublicCausal

/-! Compile the stopped §5 stage on its fixed private seed into a rule
which chooses addresses from the answers to previous batches. -/
namespace Paper01.Upper.EarlyPublicStage
open DenseStage GroupedParameters StageBudget
noncomputable section
variable {n : ℕ} [NeZero n]

theorem exec_coupled (A A' : Matrix n) (a ξ : ℝ) (j : ℕ) (v : ℝ) (u : unitInterval) :
    DensePairCausal.Coupled A A' (EarlyPublicRun.exec A a ξ j v u) (EarlyPublicRun.exec A' a ξ j v u) := by
  let e := tolerance j
  let T := steps a e
  let R := survey n a e ξ
  let L := potentialDepth n
  let st := GroupedMain.base n (columns n a e ξ) (k n a e ξ)
  let z := GroupedPrivateTrial.expand T u
  have endAt : 0+T=T := Nat.zero_add T
  have h := EarlyPublicCausal.exec_coupled T (H a) R v (delta a e) L T 0 st z endAt
    (GroupedReadState.obs_zero A A' st T v (delta a e) L)
  rw [EarlyPublicDecision.exec_eq A T (H a) R v (delta a e) L T 0 st z endAt.le,
      EarlyPublicDecision.exec_eq A' T (H a) R v (delta a e) L T 0 st z endAt.le] at h
  rw [EarlyPublicRun.exec_eq_raw A a ξ j v u, EarlyPublicRun.exec_eq_raw A' a ξ j v u]
  exact h

private theorem readAgree (a ξ : ℝ) (j : ℕ) (x : DenseOuter.State n) (u : unitInterval)
    {A B : Board n} {t : ℕ} (h : CausalCompiler.agree (activePlan a ξ j x u) A B t) :
    DenseStageCausality.ReadAgree (realBoard A) (realBoard B) ((actual a ξ j x u A).2.take t) := by
  have hall := BatchListPlan.covers (fun c => A c = B c) (actual a ξ j x u A).2 t h
  intro S hS i k hik
  exact congrArg (fun z : ℚ => (z:ℝ)) (hall S hS (i,k) hik)

private theorem active_causal (a ξ : ℝ) (j : ℕ) (x : DenseOuter.State n) (u : unitInterval) :
    CausalCompiler.Causal (fun _ => True) (activePlan a ξ j x u)
      (fun A => advance a ξ A j x (draw a ξ A j x u)) (3*steps a (tolerance j)) := by
  constructor
  · intro A B _ _ t _ h
    have he := (exec_coupled (realBoard A) (realBoard B) a ξ j (DenseOuter.mid x) u).next t
      (readAgree a ξ j x u h)
    exact ((BatchListPlan.packet_take _ t).symm.trans
      (congrArg (fun bs => BatchListPlan.packet bs t) he)).trans (BatchListPlan.packet_take _ t)
  · intro A B _ _ h
    have hp := readAgree a ξ j x u h
    have hl : (actual a ξ j x u A).2.length ≤ 3*steps a (tolerance j) := EarlyPublicRun.slot_bound ..
    rw [List.take_of_length_le hl] at hp
    have he := (exec_coupled (realBoard A) (realBoard B) a ξ j (DenseOuter.mid x) u).all hp
    have replies := congrArg Prod.fst he
    change EarlyPublicProbability.reply (realBoard A) a ξ j (DenseOuter.mid x) (draw a ξ A j x u) =
      EarlyPublicProbability.reply (realBoard B) a ξ j (DenseOuter.mid x) (draw a ξ B j x u) at replies
    simp only [advance, GroupedOuter.step, replies]

theorem causal (a ξ : ℝ) (j : ℕ) (x : DenseOuter.State n) (u : unitInterval) :
    CausalCompiler.Causal (fun _ => True) (plan a ξ j x u)
      (fun A => advance a ξ A j x (draw a ξ A j x u)) (3*steps a (tolerance j)) := by
  cases x with
  | none =>
    constructor
    · intro A B _ _ t _ _
      simp [plan]
    · intro A B _ _ _
      simp [advance, GroupedOuter.step]
  | some b => exact active_causal a ξ j (some b) u

#print axioms exec_coupled
#print axioms causal
end
end Paper01.Upper.EarlyPublicStage
