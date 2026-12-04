import AdaptiveTranscript
import Mathlib.Tactic

/-! Compiling a deterministic adaptive state machine to the paid-query
transcript. Every transition is permitted to depend only on answers requested
in its current batch. Duplicate entries count at every occurrence. -/
namespace Paper01.TightBatchMachine
open Adaptive
noncomputable section

structure Machine (Cell Answer State : Type*) where
  batch : State → List Cell
  step : State → (Cell → Answer) → State
  local_step : ∀ s (A B : Cell → Answer),
    (∀ q ∈ batch s, A q = B q) → step s A = step s B

variable {Cell Answer State : Type*}

def iterate (M : Machine Cell Answer State) (s0 : State) (A : Cell → Answer) : ℕ → State
  | 0 => s0
  | t+1 => M.step (iterate M s0 A t) A

def decode (M : Machine Cell Answer State) (s0 : State) :
    Transcript Cell Answer → State
  | [] => s0
  | b :: prior => by
    classical
    let prev := decode M s0 prior
    exact if h : ∃ B : Cell → Answer, ∀ p ∈ b, B p.1 = p.2 then
      M.step prev h.choose else prev

def ask (M : Machine Cell Answer State) (s0 : State) : Rule Cell Answer :=
  fun _ tr => M.batch (decode M s0 tr)

theorem replay (M : Machine Cell Answer State) (s0 : State) (A : Cell → Answer) (t : ℕ) :
    decode M s0 (run (ask M s0) (fun _ => A) t) = iterate M s0 A t := by
  classical
  induction t with
  | zero => rfl
  | succ t ih =>
    let tr := run (ask M s0) (fun _ => A) t
    let qs := M.batch (decode M s0 tr)
    let b := qs.map (fun q => (q,A q))
    have ok : ∃ B : Cell → Answer, ∀ p ∈ b, B p.1 = p.2 := by
      refine ⟨A, ?_⟩
      intro p hp
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
      rfl
    change decode M s0 (b :: tr) = M.step (iterate M s0 A t) A
    rw [decode, dif_pos ok]
    have actual : M.step (decode M s0 tr) ok.choose = M.step (decode M s0 tr) A :=
      M.local_step _ _ _ (fun q hq => ok.choose_spec (q,A q)
        (List.mem_map.mpr ⟨q,hq,rfl⟩))
    exact actual.trans (congrArg (fun s => M.step s A) ih)

theorem paid (M : Machine Cell Answer State) (s0 : State) (A : Cell → Answer) (t : ℕ) :
    queryCount (run (ask M s0) (fun _ => A) t) =
      ∑ j ∈ Finset.range t, (M.batch (iterate M s0 A j)).length := by
  rw [←sum_range_batch_lengths]
  apply Finset.sum_congr rfl
  intro j _
  simp [ask, replay]

theorem cost_le (M : Machine Cell Answer State) (s0 : State) (A : Cell → Answer)
    (t W : ℕ) (hw : ∀ j < t, (M.batch (iterate M s0 A j)).length ≤ W) :
    queryCount (run (ask M s0) (fun _ => A) t) ≤ t*W := by
  rw [paid]
  simpa using (Finset.sum_le_sum (s := Finset.range t)
    (g := fun _ => W) (fun j hj => hw j (Finset.mem_range.mp hj)))

variable {Addr Bit : Type*}

/-- Every large-alphabet cell is decoded by a predetermined list of physical
addresses. The compiler preserves the round schedule and charges all probes. -/
structure Encoding (Cell Answer Addr Bit : Type*) where
  probes : Cell → List Addr
  read : (Addr → Bit) → Cell → Answer
  local_read : ∀ A B q, (∀ p ∈ probes q, A p = B p) → read A q = read B q

def lift (M : Machine Cell Answer State) (E : Encoding Cell Answer Addr Bit) :
    Machine Addr Bit State where
  batch s := (M.batch s).flatMap E.probes
  step s A := M.step s (E.read A)
  local_step s A B h := M.local_step s _ _ (fun q hq => E.local_read A B q
    (fun p hp => h p (List.mem_flatMap.mpr ⟨q,hq,hp⟩)))

@[simp] theorem lift_iterate (M : Machine Cell Answer State)
    (E : Encoding Cell Answer Addr Bit) (s0 : State) (A : Addr → Bit) (t : ℕ) :
    iterate (lift M E) s0 A t = iterate M s0 (E.read A) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (fun s => M.step s (E.read A)) ih

private theorem length_flatmap (f : Cell → List Addr) (d : ℕ)
    (hd : ∀ q, (f q).length = d) (qs : List Cell) :
    (qs.flatMap f).length = d * qs.length := by
  induction qs with
  | nil => simp
  | cons q qs ih => simp [List.flatMap_cons,hd,ih,Nat.mul_add,Nat.add_comm]

theorem lift_paid (M : Machine Cell Answer State) (E : Encoding Cell Answer Addr Bit)
    (d : ℕ) (hd : ∀ q, (E.probes q).length = d) (s0 : State) (A : Addr → Bit) (t : ℕ) :
    queryCount (run (ask (lift M E) s0) (fun _ => A) t) =
      d * queryCount (run (ask M s0) (fun _ => E.read A) t) := by
  rw [paid, paid, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [lift_iterate]
  exact length_flatmap E.probes d hd _

#print axioms replay
#print axioms paid
#print axioms lift_paid
end
end Paper01.TightBatchMachine
