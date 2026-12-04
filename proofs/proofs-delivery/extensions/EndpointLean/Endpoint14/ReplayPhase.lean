import AdaptiveTranscript
import Endpoint14.Phase

/-! Same-batch, transcript-level oracle reductions for the public phase encoding.
Lists charge every occurrence of an address, including repeated requests. -/
namespace Endpoint14.ReplayPhase

open Paper01.Adaptive
open Endpoint14.Phase

/-- A whole source batch is translated before any of its answers are available. -/
structure BatchCode (A X B Y : Type*) where
  send : List A → List B
  read : List A → List (B × Y) → List (A × X)

/-- All requested addresses, with repetitions, ordered newest batch first. -/
def addresses {A X : Type*} : Transcript A X → List A
  | [] => []
  | batch :: prior => batch.map Prod.fst ++ addresses prior

noncomputable def distinctQueries {A X : Type*} (h : Transcript A X) : ℕ := by
  classical
  exact (addresses h).toFinset.card

theorem addresses_succ {A X : Type*} (ask : Rule A X) (oracle : ℕ → A → X) (t : ℕ) :
    addresses (run ask oracle (t+1)) =
      ask t (run ask oracle t) ++ addresses (run ask oracle t) := by
  simp [run, addresses, List.map_map, Function.comp_def]

namespace BatchCode
variable {A X B Y : Type*} (c : BatchCode A X B Y)

/-- Recover each source batch by rerunning the source rule on earlier decoded answers.
The input is newest-first, just as in `Paper01.Adaptive.run`. -/
def replay (ask : Rule A X) : Transcript B Y → Transcript A X
  | [] => []
  | batch :: prior =>
    let h := replay ask prior
    c.read (ask prior.length h) batch :: h

def compile (ask : Rule A X) : Rule B Y :=
  fun t h => c.send (ask t (c.replay ask h))

variable (ask : Rule A X) (src : A → X) (dst : B → Y)

def Faithful : Prop :=
  ∀ qs, c.read qs ((c.send qs).map (fun b => (b, dst b))) =
    qs.map (fun a => (a, src a))

theorem exact_replay (ok : c.Faithful src dst) (rounds : ℕ) :
    c.replay ask (run (c.compile ask) (fun _ => dst) rounds) =
      run ask (fun _ => src) rounds := by
  induction rounds with
  | zero => rfl
  | succ t ih =>
    simp only [run, replay, compile, run_length, ih, ok _]

theorem exact_cost (ok : c.Faithful src dst) (k : ℕ)
    (hs : ∀ qs, (c.send qs).length = k * qs.length) (rounds : ℕ) :
    queryCount (run (c.compile ask) (fun _ => dst) rounds) =
      k * queryCount (run ask (fun _ => src) rounds) := by
  induction rounds with
  | zero => simp [run, queryCount]
  | succ t ih =>
    rw [queryCount_succ, queryCount_succ, compile, hs, c.exact_replay ask src dst ok, ih,
      Nat.mul_add]

theorem exact_addresses (ok : c.Faithful src dst) (probes : A → List B)
    (hs : ∀ qs, c.send qs = qs.flatMap probes) (rounds : ℕ) :
    addresses (run (c.compile ask) (fun _ => dst) rounds) =
      (addresses (run ask (fun _ => src) rounds)).flatMap probes := by
  induction rounds with
  | zero => rfl
  | succ t ih =>
    rw [addresses_succ, addresses_succ, compile, hs, c.exact_replay ask src dst ok, ih,
      List.flatMap_append]

/-- Only the first visit to an address is charged, across the whole run.
Repeated reads in different source batches therefore contribute only once. -/
theorem distinct_cost (ok : c.Faithful src dst) (probes : A → List B)
    (hs : ∀ qs, c.send qs = qs.flatMap probes) (k : ℕ) (hk : ∀ a, (probes a).length ≤ k)
    (rounds : ℕ) :
    distinctQueries (run (c.compile ask) (fun _ => dst) rounds) ≤
      k * distinctQueries (run ask (fun _ => src) rounds) := by
  classical
  unfold distinctQueries
  rw [c.exact_addresses ask src dst ok probes hs rounds]
  let xs := addresses (run ask (fun _ => src) rounds)
  have hset : (xs.flatMap probes).toFinset = xs.toFinset.biUnion (fun a => (probes a).toFinset) := by
    ext b
    simp
  change (xs.flatMap probes).toFinset.card ≤ k * xs.toFinset.card
  rw [hset, Nat.mul_comm k]
  exact Finset.card_biUnion_le_card_mul _ _ _ (fun a _ => (probes a).toFinset_card_le.trans (hk a))

end BatchCode

abbrev Logical (I J : Type) := I × J
abbrev Physical (I J : Type) := (I × Bool) × (J × Bool)
variable {I J : Type}

def forgetPhase (q : Physical I J) : Logical I J := (q.1.1, q.2.1)

def physicalCode : BatchCode (Physical I J) ℚ (Logical I J) Entry where
  send qs := qs.map forgetPhase
  read qs ans := qs.zipWith (fun q a => (q, bit a.2 q.1.2 q.2.2)) ans

theorem physical_faithful (B : I → J → Entry) :
    physicalCode.Faithful (fun q => binaryBoard B q.1 q.2) (fun q => B q.1 q.2) := by
  intro qs
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    change (_, _) :: _ = (_, _) :: _
    exact congrArg (List.cons _) ih

/-- Each fixed private tape is an arbitrary rule. Its full physical transcript is
recovered after the same number of rounds on the logical board, with equal cost
when repeated queries are charged individually. -/
theorem physical_to_logical (B : I → J → Entry) (ask : Rule (Physical I J) ℚ) (rounds : ℕ) :
    let src := fun q : Physical I J => binaryBoard B q.1 q.2
    let dst := fun q : Logical I J => B q.1 q.2
    let h := run (physicalCode.compile ask) (fun _ => dst) rounds
    physicalCode.replay ask h = run ask (fun _ => src) rounds ∧
      queryCount h = queryCount (run ask (fun _ => src) rounds) := by
  refine ⟨physicalCode.exact_replay _ _ _ (physical_faithful B) _, ?_⟩
  simpa only [Nat.one_mul] using
    (physicalCode.exact_cost ask _ _ (physical_faithful B) 1
      (by intro qs; simp [physicalCode]) rounds)

def twoSend : List (Logical I J) → List (Physical I J)
  | [] => []
  | q :: qs =>
    ((q.1, false), (q.2, false)) :: ((q.1, false), (q.2, true)) :: twoSend qs

def phaseEntry (a b : ℚ) : Entry :=
  if a = 0 then .neg else if b = 0 then .zero else .pos

@[simp] theorem phaseEntry_bits (e : Entry) :
    phaseEntry (bit e false false) (bit e false true) = e := by
  cases e <;> norm_num [bit, phaseEntry]

def twoRead : List (Logical I J) → List (Physical I J × ℚ) → List (Logical I J × Entry)
  | q :: qs, a :: b :: rest => (q, phaseEntry a.2 b.2) :: twoRead qs rest
  | _, _ => []

def logicalCode : BatchCode (Logical I J) Entry (Physical I J) ℚ :=
  ⟨twoSend, twoRead⟩

theorem logical_faithful (B : I → J → Entry) :
    logicalCode.Faithful (fun q => B q.1 q.2) (fun q => binaryBoard B q.1 q.2) := by
  intro qs
  change twoRead qs ((twoSend qs).map _) = _
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [twoSend, List.map_cons, twoRead, binaryBoard, phaseEntry_bits]
    exact congrArg (List.cons (q, B q.1 q.2)) ih

theorem twoSend_length (qs : List (Logical I J)) : (twoSend qs).length = 2 * qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [twoSend, List.length_cons, ih]
    omega

/-- On the physical board two public bits recover a complete signed response.
Both addresses are issued in the same batch, also for adaptive logical rules. -/
theorem logical_to_physical (B : I → J → Entry) (ask : Rule (Logical I J) Entry) (rounds : ℕ) :
    let src := fun q : Logical I J => B q.1 q.2
    let dst := fun q : Physical I J => binaryBoard B q.1 q.2
    let h := run (logicalCode.compile ask) (fun _ => dst) rounds
    logicalCode.replay ask h = run ask (fun _ => src) rounds ∧
      queryCount h = 2 * queryCount (run ask (fun _ => src) rounds) := by
  exact ⟨logicalCode.exact_replay _ _ _ (logical_faithful B) _,
    logicalCode.exact_cost _ _ _ (logical_faithful B) 2 twoSend_length _⟩

/-- With a global cache (one charge per distinct address), simulating a
physical algorithm on the logical board never increases its paid cost. -/
theorem physical_to_logical_distinct (B : I → J → Entry) (ask : Rule (Physical I J) ℚ)
    (rounds : ℕ) :
    distinctQueries (run (physicalCode.compile ask) (fun _ q => B q.1 q.2) rounds) ≤
      distinctQueries (run ask (fun _ q => binaryBoard B q.1 q.2) rounds) := by
  let probes (q : Physical I J) := [forgetPhase q]
  have hs (qs : List (Physical I J)) : physicalCode.send qs = qs.flatMap probes := by
    change qs.map forgetPhase = qs.flatMap probes
    induction qs with
    | nil => rfl
    | cons q qs ih => exact congrArg (List.cons (forgetPhase q)) ih
  simpa only [Nat.one_mul] using
    (physicalCode.distinct_cost ask _ _ (physical_faithful B) probes hs 1
      (fun _ => Nat.le_refl 1) rounds)

/-- Conversely, the union of all bit addresses costs at most twice the number
of distinct queried signed entries, even if the latter recur across rounds. -/
theorem logical_to_physical_distinct (B : I → J → Entry) (ask : Rule (Logical I J) Entry)
    (rounds : ℕ) :
    distinctQueries (run (logicalCode.compile ask) (fun _ q => binaryBoard B q.1 q.2) rounds) ≤
      2 * distinctQueries (run ask (fun _ q => B q.1 q.2) rounds) := by
  let probes (q : Logical I J) : List (Physical I J) :=
    [((q.1,false),(q.2,false)), ((q.1,false),(q.2,true))]
  have hs (qs : List (Logical I J)) : logicalCode.send qs = qs.flatMap probes := by
    change twoSend qs = qs.flatMap probes
    induction qs with
    | nil => rfl
    | cons q qs ih => exact congrArg (fun tail => probes q ++ tail) ih
  exact logicalCode.distinct_cost ask _ _ (logical_faithful B) probes hs 2
    (fun _ => Nat.le_refl 2) rounds

end Endpoint14.ReplayPhase
