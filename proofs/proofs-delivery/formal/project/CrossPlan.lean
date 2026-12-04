import CrossPlanBase
import CrossLocal
import CausalCompiler

/-! Causality of the alternating raw schedule. The first 2t answers determine
the retained action sets at stage t. One additional rectangle determines the
security strategies and value at that stage. These facts apply to two arbitrary
rational oracles, so they also cover the alternative completions considered by
paper 01's history-only compiler. -/
namespace BinaryReduction.CrossPlan

open Finset CrossHistory CrossRun CrossLocal Paper01.Upper.CausalCompiler
noncomputable section

variable {n m : ℕ} [NeZero n] {δ : ℝ} (hδ : 0 < δ) (r c : Fin m → Fin n)

def requests (A : Oracle n) (t : ℕ) : List (Cell n) := (cells hδ r c A t).toList

private theorem seen_pay {A B : Oracle n} {u j : ℕ}
    (past : agree (requests hδ r c) A B u) (hj : j < u) :
    Agree (pay A) (pay B) (cells hδ r c A j) := by
  intro q hq
  have h := past j hj q (by simpa only [requests, mem_toList] using hq)
  rcases q with ⟨i,l⟩
  change max 0 (min 1 (A (i,l) : ℝ)) = max 0 (min 1 (B (i,l) : ℝ))
  rw [h]

private theorem read_rect {A B : Oracle n} {u t : ℕ}
    (past : agree (requests hδ r c) A B u) (ht : 2*t < u) :
    Agree (pay A) (pay B) (rect (state hδ r c A t)) := by
  simpa only [cells_even, rect] using seen_pay hδ r c past ht

private theorem read_scan {A B : Oracle n} {u t : ℕ}
    (past : agree (requests hδ r c) A B u) (ht : 2*t+1 < u) :
    Agree (pay A) (pay B) (scan (tupleAt hδ r c A t)) := by
  simpa only [cells_odd, scan] using seen_pay hδ r c past ht

private theorem state0 (A : Oracle n) : state hδ r c A 0 = seed r c := rfl

private theorem state_succ (A : Oracle n) (t : ℕ) : state hδ r c A (t+1) =
    extend (pay A) δ (state hδ r c A t) (select (pay A) (pay_range A) hδ t (state hδ r c A t)) := rfl

private theorem state_step {A B : Oracle n} (t : ℕ)
    (prev : state hδ r c A t = state hδ r c B t)
    (hr : Agree (pay A) (pay B) (rect (state hδ r c A t)))
    (hs : Agree (pay A) (pay B) (scan (tupleAt hδ r c A t))) :
    state hδ r c A (t+1) = state hδ r c B (t+1) :=
  (state_succ hδ r c A t).trans <| (extend_eq (pay_range A) (pay_range B) hδ _ t hr hs).trans <|
    (congrArg (fun S => extend (pay B) δ S (select (pay B) (pay_range B) hδ t S)) prev).trans <|
      (state_succ hδ r c B t).symm

set_option maxHeartbeats 350000 in
theorem state_agree {A B : Oracle n} {u : ℕ}
    (past : agree (requests hδ r c) A B u) (t : ℕ) (ht : 2*t ≤ u) :
    state hδ r c A t = state hδ r c B t := by
  induction t with
  | zero => exact (state0 hδ r c A).trans (state0 hδ r c B).symm
  | succ t ih =>
    have prev := ih (by omega)
    have hr := read_rect hδ r c past (by omega : 2*t<u)
    have hs := read_scan hδ r c past (by omega : 2*t+1<u)
    exact state_step hδ r c t prev hr hs

set_option maxHeartbeats 350000 in
theorem causal {O : Type} (N : ℕ) (F : (Fin (N+1) → Phase (Fin n) (Fin n)) → O) :
    Causal (fun _ => True) (requests hδ r c) (fun A => F (stream hδ r c A N)) (2*N+1) := by
  constructor
  · intro A B _ _ u _ past
    let t := u/2
    by_cases he : u%2=0
    · have eu : u=2*t := by dsimp [t]; omega
      have es := state_agree hδ r c past t (by omega)
      rw [eu]
      simp only [requests, cells_even, es]
    · have eu : u=2*t+1 := by dsimp [t]; omega
      have es := state_agree hδ r c past t (by omega)
      have hr := read_rect hδ r c past (by omega : 2*t<u)
      have et : tupleAt hδ r c A t = tupleAt hδ r c B t := by
        unfold tupleAt
        rw [← es]
        exact pick_eq (pay_range A) (pay_range B) hδ _ hr
      rw [eu]
      simp only [requests, cells_odd, et]
  · intro A B _ _ past
    apply congrArg F
    funext t
    have ht := t.isLt
    have es := state_agree hδ r c past t (by omega)
    have hr := read_rect hδ r c past (by omega : 2*(t:ℕ)<2*N+1)
    change select (pay A) (pay_range A) hδ t (state hδ r c A t) =
      select (pay B) (pay_range B) hδ t (state hδ r c B t)
    rw [← es]
    exact select_eq (pay_range A) (pay_range B) hδ _ t hr

#print axioms causal
end
end BinaryReduction.CrossPlan

