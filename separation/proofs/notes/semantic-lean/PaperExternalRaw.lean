import PaperSeven

/-!
Raw query semantics for Lemma 7. A continuation receives only the rational
answers at its own requests. A trace contains the requests and the same
answers, extended by zero elsewhere for a fixed representation.
-/
namespace Review.Scan.OpenRule
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Review.Engine Bandit Filter
open scoped Classical
noncomputable section
variable {n T r : ℕ} {X : Type}

/-- A deterministic, adaptively chosen sequence of at most `r` batches.
A leaf may return at any depth. Private memory can be captured in `k`. -/
inductive Script (n : ℕ) (X : Type) : ℕ → Type where
  | pure {r : ℕ} (x : X) : Script n X r
  | ask {r : ℕ} (d : Finset (Cell n)) (k : (↥d → ℚ) → Script n X r) : Script n X (r+1)

def Script.exec : {m : ℕ} → Script n X m → Board n → X
  | _, .pure x, _ => x
  | _, .ask _ k, A => (k fun i => A i).exec A

def mask (d : Finset (Cell n)) (A : Board n) : Board n :=
  fun i => if i ∈ d then A i else 0

def Script.trace : {m : ℕ} → Script n X m → Board n →
    List (Finset (Cell n) × Board n)
  | _, .pure _, _ => []
  | _, .ask d k, A => (d, mask d A) :: (k fun i => A i).trace A

def rawCharge (L : List (Finset (Cell n) × Board n)) := (L.map (fun e => e.1.card)).sum

theorem Script.length_le (p : Script n X r) (A : Board n) : (p.trace A).length ≤ r := by
  induction p with
  | pure => simp [trace]
  | ask d k ih => simpa only [trace, List.length_cons] using Nat.succ_le_succ (ih fun i => A i)

theorem Script.visible (p : Script n X r) (A B : Board n)
    (h : ∀ e ∈ p.trace A, ∀ i ∈ e.1, A i = B i) :
    p.trace A = p.trace B ∧ p.exec A = p.exec B := by
  induction p with
  | pure => simp [trace, exec]
  | ask d k ih =>
    rw [trace] at h
    have a : ∀ i ∈ d, A i = B i := h _ List.mem_cons_self
    have m : mask d A = mask d B := by
      funext i
      simp only [mask]
      split
      · exact a _ ‹_›
      · rfl
    have e : (fun i : ↥d => A i) = (fun i : ↥d => B i) :=
      funext fun i => a i i.property
    obtain ⟨ht,hx⟩ := ih (fun i => A i) fun f hf => h _ (List.mem_cons_of_mem _ hf)
    simp only [trace, exec, m, ← e, ht, hx, and_self]

/-- The trace never discloses an answer at a cell outside its batch. -/
theorem Script.answers (p : Script n X r) (A : Board n)
    (e : Finset (Cell n) × Board n) (h : e ∈ p.trace A) (i : Cell n) :
    e.2 i = if i ∈ e.1 then A i else 0 := by
  induction p with
  | pure => simp [trace] at h
  | ask d k ih =>
    rw [trace, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact ih _ h

/-- The preimage of a trace is exactly the set of boards that reproduce its
responses, including for repeated queries and early returns. -/
theorem Script.trace_iff (p : Script n X r) (A B : Board n) :
    p.trace A = p.trace B ↔ ∀ e ∈ p.trace A, ∀ i ∈ e.1, A i = B i := by
  refine ⟨?_, fun h => (p.visible A B h).1⟩
  intro eq e he i hi
  have a := p.answers A e he i
  have b := p.answers B e (eq ▸ he) i
  simpa only [if_pos hi] using a.symm.trans b

/-- Update a provisional grid only on the queried cells. -/
def record (b : Grid n T) (d : Finset (Cell n)) (a : ↥d → ℚ) : Grid n T :=
  fun c => if h : c ∈ d then snap T (a ⟨c,h⟩) else b c

def unfoldPlan (P : Plan n T r X) : (k : ℕ) → ℕ → Grid n T → Script n X k
  | 0, _, b => .pure (P.out b)
  | k+1, t, b => .ask (P.ask b t) fun a =>
    unfoldPlan P k (t+1) (record b (P.ask b t) a)

/-- Compile from a fixed placeholder grid, before any input has been seen. -/
def realize (P : Plan n T r X) : Script n X r := unfoldPlan P r 0 (fun _ => 0)

theorem unfoldPlan_correct (P : Plan n T r X) (A : Board n) (k t : ℕ) (b : Grid n T)
    (h : t + k = r) (seen : agree P.ask (grid T A) b t) :
    (unfoldPlan P k t b).exec A = P.out (grid T A) ∧
    rawCharge ((unfoldPlan P k t b).trace A) + paid P.ask (grid T A) t =
      paid P.ask (grid T A) r ∧
    (unfoldPlan P k t b).trace A =
      List.ofFn (fun i : Fin k =>
        let d := P.ask (grid T A) (t + i.val)
        (d, mask d A)) := by
  induction k generalizing t b with
  | zero =>
    rw [Nat.add_zero] at h
    subst t
    simp only [unfoldPlan, Script.exec, Script.trace, rawCharge, List.map_nil, List.sum_nil,
      zero_add, (P.obs _ _ seen).symm, List.ofFn_zero, and_self]
  | succ k ih =>
    have q := P.step t (by omega) (grid T A) b seen
    let b' := record b (P.ask b t) (fun i => A i)
    have step : agree P.ask (grid T A) b' (t+1) := by
      intro j hj i hi
      by_cases mem : i ∈ P.ask b t
      · simp [board, grid, b', record, mem]
      · have earlier : j < t := by
          by_contra! ge
          obtain rfl : j = t := by omega
          exact mem (q ▸ hi)
        simpa [board, b', record, mem] using seen j earlier i hi
    obtain ⟨hx, hc, ht⟩ := ih (t+1) b' (by omega) step
    refine ⟨hx, ?_, ?_⟩
    · rw [paid_next, q] at hc
      rw [unfoldPlan, Script.trace, ← hc]
      simp only [rawCharge, List.map_cons, List.sum_cons, b']
      omega
    · rw [unfoldPlan, Script.trace, List.ofFn_succ]
      have shift (i : Fin k) : t + i.succ.val = t + 1 + i.val := by
        rw [Fin.val_succ]
        omega
      simp only [Fin.val_zero, Nat.add_zero, shift, q]
      exact congrArg (List.cons _) ht

theorem realize_exec (P : Plan n T r X) (A : Board n) :
    (realize P).exec A = P.out (grid T A) := by
  exact (unfoldPlan_correct P A r 0 _ (Nat.zero_add _) (by simp [agree])).1

theorem realize_charge (P : Plan n T r X) (A : Board n) :
    rawCharge ((realize P).trace A) = paid P.ask (grid T A) r := by
  simpa [paid, realize] using
    (unfoldPlan_correct P A r 0 (fun _ => 0) (Nat.zero_add _) (by simp [agree])).2.1

/-- The order, sets, and rational responses of all batches are preserved.
Thus the grid calculation also supplies the full *raw* observable history. -/
theorem realize_trace (P : Plan n T r X) (A : Board n) :
    (realize P).trace A =
      List.ofFn (fun i : Fin r =>
        let d := P.ask (grid T A) i.val
        (d, mask d A)) := by
  simpa only [realize, Nat.zero_add] using
    (unfoldPlan_correct P A r 0 (fun _ => 0) (Nat.zero_add _) (by simp [agree])).2.2

theorem realize_length (P : Plan n T r X) (A : Board n) :
    ((realize P).trace A).length = r := by
  rw [realize_trace, List.length_ofFn]


/-! A converse for arbitrary bounded programs. The usual description of
a program at fixed private randomness and initial state specifies its
stopping time, requests and result on every board. These functions need
only obey the observable-history condition. In particular, they need not
factor through any prior finite discretization of the rational answers. -/

def rawAgree (ask : Board n → ℕ → Finset (Cell n)) (A B : Board n) (t : ℕ) :=
  ∀ j < t, ∀ i ∈ ask A j, A i = B i

structure RawPolicy (n r : ℕ) (X : Type) where
  stop : Board n → ℕ
  ask : Board n → ℕ → Finset (Cell n)
  out : Board n → X
  bound : ∀ A, stop A ≤ r
  step : ∀ t < r, ∀ A B, rawAgree ask A B t →
    (t < stop A ↔ t < stop B) ∧ (t < stop A → ask A t = ask B t)
  obs : ∀ A B, rawAgree ask A B (stop A) → out A = out B

namespace RawPolicy

def fill (b : Board n) (d : Finset (Cell n)) (a : ↥d → ℚ) : Board n :=
  fun i => if h : i ∈ d then a ⟨i,h⟩ else b i

def buildTree (P : RawPolicy n r X) : (k : ℕ) → ℕ → Board n → Script n X k
  | 0, _, b => .pure (P.out b)
  | k+1, t, b => if t < P.stop b then
      .ask (P.ask b t) fun a => P.buildTree k (t+1) (fill b (P.ask b t) a)
    else .pure (P.out b)

def script (P : RawPolicy n r X) : Script n X r := P.buildTree r 0 (fun _ => 0)

theorem buildTree_correct (P : RawPolicy n r X) (A : Board n)
    (k t : ℕ) (b : Board n) (h : t+k = r) (le : t ≤ P.stop A)
    (seen : rawAgree P.ask A b t) :
    (P.buildTree k t b).exec A = P.out A ∧
    (P.buildTree k t b).trace A = (List.range' t (P.stop A - t)).map
      (fun j => (P.ask A j, mask (P.ask A j) A)) := by
  induction k generalizing t b with
  | zero =>
    have ht : t = P.stop A := by
      have := P.bound A
      omega
    subst t
    simp [buildTree, Script.exec, Script.trace, (P.obs A b seen).symm]
  | succ k ih =>
    obtain ⟨cont, next⟩ := P.step t (by omega) A b seen
    by_cases go : t < P.stop A
    · have q := next go
      let b' := fill b (P.ask b t) (fun i => A i)
      have step : rawAgree P.ask A b' (t+1) := by
        intro j hj i hi
        by_cases mem : i ∈ P.ask b t
        · simp [b', fill, mem]
        · have earlier : j < t := by
            by_contra! ge
            obtain rfl : j = t := by omega
            exact mem (q ▸ hi)
          simpa [b', fill, mem] using seen j earlier i hi
      obtain ⟨hx,ht⟩ := ih (t+1) b' (by omega) go step
      rw [buildTree, if_pos (cont.mp go)]
      refine ⟨hx, ?_⟩
      rw [Script.trace, show P.stop A - t = P.stop A - (t+1) + 1 by omega,
        List.range'_succ, List.map_cons, q]
      exact congrArg (List.cons _) ht
    · have ng := mt cont.mpr go
      rw [buildTree, if_neg ng]
      obtain rfl : t = P.stop A := by omega
      simp [Script.exec, Script.trace, (P.obs A b seen).symm]

/-- The same decision tree works on every board, preserving even early
stops, empty requests and the order and responses of all live batches. -/
theorem script_correct (P : RawPolicy n r X) (A : Board n) :
    P.script.exec A = P.out A ∧
    P.script.trace A = (List.range' 0 (P.stop A)).map
      (fun j => (P.ask A j, mask (P.ask A j) A)) := by
  simpa only [script, Nat.sub_zero] using
    P.buildTree_correct A r 0 (fun _ => 0) (Nat.zero_add _) (Nat.zero_le _) (by simp [rawAgree])

theorem script_length (P : RawPolicy n r X) (A : Board n) :
    (P.script.trace A).length = P.stop A := by
  rw [(P.script_correct A).2, List.length_map, List.length_range']

theorem script_charge (P : RawPolicy n r X) (A : Board n) :
    rawCharge (P.script.trace A) =
      ((List.range' 0 (P.stop A)).map (fun j => (P.ask A j).card)).sum := by
  rw [rawCharge, (P.script_correct A).2, List.map_map]
  rfl

#check script_correct
#check script_length
#check script_charge
#print axioms script_length
#print axioms script_charge
#print axioms script_correct
end RawPolicy

namespace Script
variable {s : ℕ} {Y : Type}

/-- Rebudgeting a computation does not insert any dummy queries. -/
def widen : {m l : ℕ} → Script n X m → m ≤ l → Script n X l
  | _, _, .pure x, _ => .pure x
  | _, 0, .ask _ _, h => False.elim (Nat.not_succ_le_zero _ h)
  | _, _+1, .ask d k, h => .ask d fun a => (k a).widen (Nat.le_of_succ_le_succ h)

theorem widen_exec (p : Script n X r) (h : r ≤ s) (A : Board n) :
    (p.widen h).exec A = p.exec A := by
  induction p generalizing s with
  | pure => rw [widen, exec, exec]
  | ask d k ih =>
    cases s with
    | zero => omega
    | succ s => rw [widen, exec, exec, ih]

theorem widen_trace (p : Script n X r) (h : r ≤ s) (A : Board n) :
    (p.widen h).trace A = p.trace A := by
  induction p generalizing s with
  | pure => rw [widen, trace, trace]
  | ask d k ih =>
    cases s with
    | zero => omega
    | succ s => rw [widen, trace, trace, ih]

/-- Only the restricted tuple of replies is available to the continuation. -/
def answersAt (d : Finset (Cell n)) (a : ↥d → ℚ) : Board n :=
  fun i => if h : i ∈ d then a ⟨i,h⟩ else 0

theorem answersAt_mask (d : Finset (Cell n)) (A : Board n) :
    answersAt d (fun i => A i) = mask d A := by
  funext i
  by_cases hi : i ∈ d <;> simp [answersAt, mask, hi]

def query (d : Finset (Cell n)) : Script n (Board n) 1 :=
  .ask d fun a => .pure (answersAt d a)

theorem query_exec (d : Finset (Cell n)) (A : Board n) : (query d).exec A = mask d A := by
  rw [query, exec, exec, answersAt_mask]

theorem query_trace (d : Finset (Cell n)) (A : Board n) :
    (query d).trace A = [(d, mask d A)] := by
  rw [query, trace, trace]

private def link : {m : ℕ} → Script n X m →
    (X → List (Finset (Cell n) × Board n) → Script n Y s) → Script n Y (s+m)
  | _, .pure x, k => (k x []).widen (Nat.le_add_right ..)
  | _, .ask d f, k => .ask d fun a => (f a).link fun x l => k x ((d,answersAt d a)::l)

private theorem link_correct (p : Script n X r)
    (k : X → List (Finset (Cell n) × Board n) → Script n Y s) (A : Board n) :
    (p.link k).exec A = (k (p.exec A) (p.trace A)).exec A ∧
    (p.link k).trace A = p.trace A ++ (k (p.exec A) (p.trace A)).trace A := by
  induction p generalizing k with
  | pure =>
    simp only [link, widen_exec, widen_trace, exec, trace, List.nil_append, and_self]
  | ask d f ih =>
    obtain ⟨x,t⟩ := ih (fun i => A i) (fun x l => k x ((d,mask d A)::l))
    simp only [link, exec, trace, answersAt_mask, x, t, List.cons_append, and_self]

/-- Run the next script on the result and the exact trace of the first.
Both may stop early, and the cap is the sum of their batch caps. -/
def chain (p : Script n X r)
    (k : X → List (Finset (Cell n) × Board n) → Script n Y s) : Script n Y (r+s) :=
  (p.link k).widen (Nat.add_comm s r).le

theorem chain_exec (p : Script n X r)
    (k : X → List (Finset (Cell n) × Board n) → Script n Y s) (A : Board n) :
    (p.chain k).exec A = (k (p.exec A) (p.trace A)).exec A := by
  rw [chain, widen_exec, (link_correct p k A).1]

theorem chain_trace (p : Script n X r)
    (k : X → List (Finset (Cell n) × Board n) → Script n Y s) (A : Board n) :
    (p.chain k).trace A = p.trace A ++ (k (p.exec A) (p.trace A)).trace A := by
  rw [chain, widen_trace, (link_correct p k A).2]

def map (p : Script n X r) (f : X → Y) : Script n Y r :=
  p.chain (s:=0) fun x _ => .pure (f x)

theorem map_exec (p : Script n X r) (f : X → Y) (A : Board n) :
    (p.map f).exec A = f (p.exec A) := by
  rw [map, chain_exec, exec]

theorem map_trace (p : Script n X r) (f : X → Y) (A : Board n) :
    (p.map f).trace A = p.trace A := by
  rw [map, chain_trace, trace, List.append_nil]

#check chain_exec
#check chain_trace
#check query_exec
#check query_trace
#check map_exec
#check map_trace
#print axioms chain_exec
#print axioms chain_trace
#print axioms query_exec
#print axioms query_trace
#print axioms map_exec
#print axioms map_trace
end Script

#check Script.visible
#check Script.answers
#check Script.trace_iff
#check realize_trace
#check realize_length
#print axioms Script.answers
#print axioms Script.trace_iff
#print axioms realize_trace
#print axioms realize_length
#check realize_exec
#check realize_charge
#print axioms Script.visible
#print axioms Script.length_le
#print axioms realize_exec
#print axioms realize_charge

end
end Review.Scan.OpenRule

