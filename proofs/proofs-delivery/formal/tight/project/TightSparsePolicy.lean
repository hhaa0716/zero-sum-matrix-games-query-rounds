import TightBatchMachine

/- A deterministic test for a k-column certificate, with an oracle-independent
   memory of the complete rows that violated earlier certificates. -/
namespace Paper01.TightSparsePolicy
open Finset
noncomputable section
open scoped Classical
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

abbrev Board (I J : Type*) := I → J → ℚ

def valid {k : ℕ} (v : ℚ) (A : Board I J) (q : Fin k → J) (i : I) : Prop :=
  ∑ b, A i (q b) ≤ (k:ℚ)*v

def existsCertificate (k : ℕ) (v : ℚ) (A : Board I J) : Prop :=
  ∃ q : Fin k → J, ∀ i, valid v A q i

private def selection {α : Type*} (p : α → Prop) : Option α := by
  classical
  exact if h : ∃ a, p a then some h.choose else none

private theorem selection_none {α : Type*} (p : α → Prop) :
    selection p = none ↔ ¬ ∃ a, p a := by
  classical
  unfold selection
  split <;> simp_all

private theorem selection_some {α : Type*} (p : α → Prop) {a : α}
    (h : selection p = some a) : p a := by
  classical
  unfold selection at h
  split at h
  next H => exact Option.some.inj h ▸ H.choose_spec
  next => contradiction

inductive State (I J : Type*) where
  | search (seen : Finset I) (cache : Board I J)
  | fetch (seen : Finset I) (cache : Board I J) (i : I)
  | done (b : Bool)

def candidate (k : ℕ) (v : ℚ) (S : Finset I) (cache : Board I J) :
    Option (Fin k → J) := selection (fun q => ∀ i ∈ S, valid v cache q i)

def violator {k : ℕ} (v : ℚ) (A : Board I J) (q : Fin k → J) : Option I :=
  selection (fun i => ¬ valid v A q i)

def batch (k : ℕ) (v : ℚ) : State I J → List (I × J)
  | .done _ => []
  | .search S cache => match candidate k v S cache with
    | none => []
    | some q => (univ.product (univ.image q)).toList
  | .fetch _ _ i => (({i}:Finset I).product univ).toList

def step (k : ℕ) (v : ℚ) (s : State I J) (A : Board I J) : State I J :=
  match s with
  | .done b => .done b
  | .fetch S cache i => .search (insert i S) (Function.update cache i (A i))
  | .search S cache => match candidate k v S cache with
    | none => .done false
    | some q => match violator v A q with
      | none => .done true
      | some i => .fetch S cache i

theorem step_local (k : ℕ) (v : ℚ) (s : State I J) (A B : Board I J)
    (same : ∀ q ∈ batch k v s, A q.1 q.2 = B q.1 q.2) :
    step k v s A = step k v s B := by
  cases s with
  | done b => rfl
  | fetch S cache i =>
    have he : A i = B i := funext fun j => same (i,j) (by simp [batch])
    simp [step,he]
  | search S cache =>
    cases cand : candidate k v S cache with
    | none => simp [step,cand]
    | some q =>
      have he : (fun i => ¬ valid v A q i) = (fun i => ¬ valid v B q i) := by
        funext i
        have vals (t : Fin k) : A i (q t) = B i (q t) :=
          same (i,q t) (by simp [batch,cand])
        simp only [valid, vals]
      have hit : violator v A q = violator v B q := congrArg selection he
      simp [step,cand,hit]

omit [DecidableEq I] in
theorem width (k : ℕ) (v : ℚ) (s : State I J) :
    (batch k v s).length ≤ Fintype.card I * k + Fintype.card J := by
  cases s with
  | done b => simp [batch]
  | fetch S cache i => simp [batch]
  | search S cache =>
    cases cand : candidate k v S cache with
    | none => simp [batch,cand]
    | some q =>
      have hw : (univ.image q).card ≤ k := by simpa using (Finset.card_image_le (s:=univ) (f:=q))
      simpa [batch,cand] using
        (Nat.mul_le_mul_left (Fintype.card I) hw).trans (Nat.le_add_right _ (Fintype.card J))

def run (k : ℕ) (v : ℚ) (A : Board I J) : ℕ → State I J → State I J
  | 0,s => s
  | t+1,s => run k v A t (step k v s A)

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem run_done (k : ℕ) (v : ℚ) (A : Board I J) (b : Bool) (t : ℕ) :
    run k v A t (.done b) = .done b := by
  induction t with
  | zero => rfl
  | succ n ih => exact ih

def exceptions (v : ℚ) (A : Board I J) : Finset I := by
  classical exact univ.filter (fun i => ∃ j, v < A i j)

omit [DecidableEq I] [DecidableEq J] in
private theorem viol_exception {k : ℕ} {v : ℚ} {A : Board I J} {q : Fin k → J} {i : I}
    (bad : ¬ valid v A q i) : i ∈ exceptions v A := by
  classical
  simp only [exceptions, mem_filter, mem_univ, true_and]
  by_contra! bound
  apply bad
  simpa [valid] using (sum_le_sum (s:=univ) (fun (b : Fin k) _ => bound (q b)))

omit [DecidableEq J] in
theorem search_correct (k : ℕ) (v : ℚ) (A : Board I J) (fuel : ℕ) :
    ∀ (S : Finset I) (cache : Board I J),
      (∀ i ∈ S, cache i = A i) → S ⊆ exceptions v A →
      (exceptions v A).card - S.card ≤ fuel →
      run k v A (2*fuel+1) (.search S cache) =
        .done (decide (existsCertificate k v A)) := by
  classical
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      intro S cache correct subset remaining
      cases cand : candidate k v S cache with
      | none =>
        have no : ¬ existsCertificate k v A := by
          rintro ⟨q, hq⟩
          apply ((selection_none _).mp cand)
          exact ⟨q, fun i hi => by simpa [valid, correct i hi] using hq i⟩
        simp [run,step,cand,no,run_done]
      | some q =>
        have okay : ∀ i ∈ S, valid v cache q i := selection_some _ cand
        cases viol : violator v A q with
        | none =>
          have yes : existsCertificate k v A := by
            refine ⟨q, fun i => ?_⟩
            by_contra fail
            exact ((selection_none _).mp viol) ⟨i,fail⟩
          simp [run,step,cand,viol,yes,run_done]
        | some i =>
          have bad : ¬ valid v A q i := selection_some (fun j => ¬ valid v A q j) viol
          have fresh : i ∉ S := by
            intro hi
            apply bad
            simpa [valid, correct i hi] using okay i hi
          have memb := viol_exception bad
          have sub : insert i S ⊆ exceptions v A := Finset.insert_subset memb subset
          have card := Finset.card_le_card sub
          rw [Finset.card_insert_of_notMem fresh] at card
          have fpos : 0 < fuel := by omega
          obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero fpos.ne'
          have corr : ∀ j ∈ insert i S, Function.update cache i (A i) j = A j := by
            intro j hj
            by_cases he : j=i
            · subst j; simp
            · rw [Function.update_of_ne he]
              exact correct j (Finset.mem_of_mem_insert_of_ne hj he)
          have remain : (exceptions v A).card - (insert i S).card ≤ u := by
            rw [Finset.card_insert_of_notMem fresh]
            omega
          rw [show 2*(u+1)+1 = (2*u+1)+1+1 by omega, run, run]
          simpa [step,cand,viol] using ih u (by omega) _ _ corr sub remain

def machine (k : ℕ) (v : ℚ) : TightBatchMachine.Machine (I×J) ℚ (State I J) where
  batch := batch k v
  step s a := step k v s (fun i j => a (i,j))
  local_step s _ _ same := step_local k v s _ _ same

def initial : State I J := .search ∅ (fun _ _ => 0)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
private theorem iter_step (M : TightBatchMachine.Machine (I×J) ℚ (State I J))
    (s : State I J) (a : I×J → ℚ) (t : ℕ) :
    TightBatchMachine.iterate M s a (t+1) =
      TightBatchMachine.iterate M (M.step s a) a t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (fun st => M.step st a) ih

private theorem iter_run (k : ℕ) (v : ℚ) (A : Board I J) (t : ℕ) (s : State I J) :
    TightBatchMachine.iterate (machine k v) s (fun p => A p.1 p.2) t = run k v A t s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [iter_step, run]
    exact ih _

theorem verified (k : ℕ) (v : ℚ) (A : Board I J) (H : ℕ) (bound : (exceptions v A).card≤H) :
    TightBatchMachine.iterate (machine k v) initial (fun p => A p.1 p.2) (2*H+1) =
      .done (decide (existsCertificate k v A)) := by
  rw [iter_run]
  exact search_correct k v A H ∅ _ (by simp) (by simp) (by simpa)

#print axioms verified

end
end Paper01.TightSparsePolicy
