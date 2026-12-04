import AdaptiveTranscript

/-! Pathwise implementation of successive, independently seeded interval
stages in the original transcript model. A fixed tuple of private seeds
selects a list of deterministic stages before the input is seen. Each stage
receives only its own (newest-first) batch record. A singleton certificate
stops the run at that stage boundary. Empty padding permits comparison to
the public maximal horizon without altering the answer or the query bill. -/

namespace Paper01.FareyStageRun
open Adaptive

variable {Cell Answer V : Type*}

structure Stage (Cell Answer V : Type*) where
  rounds : ℕ
  ask : Rule Cell Answer
  cert : Transcript Cell Answer → Option V

abbrev localRun (s : Stage Cell Answer V) (A : Cell → Answer) :=
  run s.ask (fun _ => A) s.rounds

/-- Drop the newest batches to recover the first stage's record. Only the
newest batches are passed to the fresh stage's own local query rule. -/
def chain : List (Stage Cell Answer V) → Rule Cell Answer
  | [] => fun _ _ => []
  | s::ss => fun t h =>
    if t < s.rounds then s.ask t h else
    let u := t-s.rounds
    if (s.cert (h.drop u)).isSome then [] else chain ss u (h.take u)

def output : List (Stage Cell Answer V) → Transcript Cell Answer → Option V
  | [], _ => none
  | s::ss, h =>
    let u := h.length - s.rounds
    (s.cert (h.drop u)).orElse fun _ => output ss (h.take u)

/-- Public termination test on a possibly partial record. Even if cert has
arbitrary behavior on partial records, it is tested only at a complete stage
boundary. Exhausting the finite stage schedule also terminates the run. -/
def shouldStop : List (Stage Cell Answer V) → Transcript Cell Answer → Bool
  | [], _ => true
  | s::ss, h =>
    if h.length < s.rounds then false else
    let u := h.length - s.rounds
    (s.cert (h.drop u)).isSome || shouldStop ss (h.take u)

def first (A : Cell → Answer) : List (Stage Cell Answer V) → Option V
  | [] => none
  | s::ss => (s.cert (localRun s A)).orElse fun _ => first A ss

/-- Sum a charge only over those stages that have to run. A stage giving a
certificate is reached and charged once, including on the last allowed stage. -/
def reachedSum (A : Cell → Answer) (f : Stage Cell Answer V → ℕ) :
    List (Stage Cell Answer V) → ℕ
  | [] => 0
  | s::ss => f s + if (s.cert (localRun s A)).isSome then 0 else reachedSum A f ss

abbrev wait (A : Cell → Answer) (ss : List (Stage Cell Answer V)) :=
  reachedSum A Stage.rounds ss

abbrev fee (A : Cell → Answer) (ss : List (Stage Cell Answer V)) :=
  reachedSum A (fun s => queryCount (localRun s A)) ss

private theorem run_prefix (s : Stage Cell Answer V) (ss : List (Stage Cell Answer V))
    (A : Cell → Answer) (t : ℕ) (ht : t ≤ s.rounds) :
    run (chain (s::ss)) (fun _ => A) t = run s.ask (fun _ => A) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [run]
    rw [ih (by omega)]
    simp only [chain, if_pos (show t<s.rounds by omega)]

private theorem take_head (h g : Transcript Cell Answer) (j : ℕ) (hj : h.length = j) :
    (h++g).take j = h := by rw [←hj,List.take_left]

private theorem drop_head (h g : Transcript Cell Answer) (j : ℕ) (hj : h.length = j) :
    (h++g).drop j = g := by rw [←hj,List.drop_left]

/-- Every completed prefix is replayed identically. After it, the public
physical record consists of the untouched prefix and either the standalone
continuation record or exactly as many empty batches as padding requires. -/
theorem split_run (s : Stage Cell Answer V) (ss : List (Stage Cell Answer V))
    (A : Cell → Answer) (j : ℕ) :
    let g := localRun s A
    run (chain (s::ss)) (fun _ => A) (s.rounds+j) =
      (if (s.cert g).isSome then List.replicate j [] else run (chain ss) (fun _ => A) j) ++ g := by
  dsimp only
  induction j with
  | zero =>
    rw [Nat.add_zero,run_prefix s ss A s.rounds le_rfl]
    cases s.cert (localRun s A) <;> rfl
  | succ j ih =>
    rw [Nat.add_succ,run,ih]
    by_cases hc : (s.cert (localRun s A)).isSome = true
    · simp only [chain, if_neg (show ¬ s.rounds+j < s.rounds by omega),
        Nat.add_sub_cancel_left, drop_head _ _ _ (List.length_replicate ..), hc, if_true,
        List.map_nil, List.replicate_succ, List.cons_append]
    · simp only [chain, if_neg (show ¬ s.rounds+j < s.rounds by omega),
        Nat.add_sub_cancel_left,drop_head _ _ _ (run_length ..),take_head _ _ _ (run_length ..),
        if_neg hc, run,List.cons_append]

private theorem output_append (s : Stage Cell Answer V) (ss : List (Stage Cell Answer V))
    (g h : Transcript Cell Answer) (hg : g.length = s.rounds) :
    output (s::ss) (h++g) = (s.cert g).orElse fun _ => output ss h := by
  simp only [output,List.length_append,hg,Nat.add_sub_cancel,
    drop_head _ _ _ rfl, take_head _ _ _ rfl]

private theorem shouldStop_append (s : Stage Cell Answer V) (ss : List (Stage Cell Answer V))
    (g h : Transcript Cell Answer) (hg : g.length = s.rounds) :
    shouldStop (s::ss) (h++g) = ((s.cert g).isSome || shouldStop ss h) := by
  simp only [shouldStop,List.length_append,hg,
    if_neg (show ¬h.length + s.rounds < s.rounds by omega),Nat.add_sub_cancel,
    drop_head _ _ _ rfl,take_head _ _ _ rfl]

/-- The operational stop time is observable from the prefix. The formula
`wait`, written with standalone runs for analysis, is its exact first time. -/
theorem observed_stopping_time (ss : List (Stage Cell Answer V)) (A : Cell → Answer) (t : ℕ) :
    shouldStop ss (run (chain ss) (fun _ => A) t) = true ↔ wait A ss ≤ t := by
  induction ss generalizing t with
  | nil => simp [shouldStop,wait,reachedSum]
  | cons s ss ih =>
    by_cases hp : t < s.rounds
    · have hw : s.rounds ≤ wait A (s::ss) := by
        change s.rounds ≤ s.rounds + _
        omega
      simp only [shouldStop,run_length,if_pos hp,Bool.false_eq_true,false_iff]
      omega
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hp)
      rw [split_run,shouldStop_append s ss _ _ (run_length ..)]
      cases hc : s.cert (localRun s A) with
      | some v => simp [wait,reachedSum,hc]
      | none =>
        have hw : wait A (s::ss) = s.rounds + wait A ss := by simp [wait,reachedSum,hc]
        simp only [hw,Option.isSome_none,Bool.false_eq_true,if_false,Bool.false_or,
          Nat.add_le_add_iff_left]
        exact ih j

private theorem count_append (h g : Transcript Cell Answer) :
    queryCount (h++g) = queryCount h + queryCount g := by
  induction h with
  | nil => simp [queryCount]
  | cons b h ih => simp [queryCount, ih, Nat.add_assoc]

private theorem count_empty_batches (j : ℕ) :
    queryCount (List.replicate j ([] : List (Cell × Answer))) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [List.replicate_succ,queryCount,ih]

/-- The first true certificate is returned at the *actual stopping round*.
Both that execution and every later padded horizon charge exactly the sum
of the standalone charges of the reached stages. -/
theorem stopped_replay (ss : List (Stage Cell Answer V)) (A : Cell → Answer) (padding : ℕ) :
    let h := run (chain ss) (fun _ => A) (wait A ss + padding)
    output ss h = first A ss ∧ queryCount h = fee A ss := by
  induction ss generalizing padding with
  | nil =>
    dsimp only [wait,fee,reachedSum,Nat.zero_add,output,first]
    refine ⟨rfl,?_⟩
    induction padding with
    | zero => rfl
    | succ j ih => simpa [run,chain,queryCount] using ih
  | cons s ss ih =>
    have len : (localRun s A).length = s.rounds := run_length ..
    cases hc : s.cert (localRun s A) with
    | some v =>
      have hwait : wait A (s::ss) = s.rounds := by simp [wait,reachedSum,hc]
      have hfee : fee A (s::ss) = queryCount (localRun s A) := by simp [fee,reachedSum,hc]
      dsimp only
      rw [hwait,split_run,hfee]
      simp only [hc,Option.isSome_some,if_true,output_append s ss _ _ len,
        count_append,count_empty_batches,Nat.zero_add,first]
      trivial
    | none =>
      have hwait : wait A (s::ss) = s.rounds + wait A ss := by
        simp [wait,reachedSum,hc]
      have hfee : fee A (s::ss) = queryCount (localRun s A) + fee A ss := by
        simp [fee,reachedSum,hc]
      dsimp only
      rw [hwait,Nat.add_assoc,split_run,hfee]
      have H := ih padding
      dsimp only at H
      simp only [hc,Option.isSome_none, Bool.false_eq_true, if_false, output_append s ss _ _ len,
        count_append, first]
      exact ⟨H.1, by rw [H.2,Nat.add_comm]⟩

theorem reached_le_total (A : Cell → Answer) (f cap : Stage Cell Answer V → ℕ)
    (ss : List (Stage Cell Answer V)) (hf : ∀ s ∈ ss, f s ≤ cap s) :
    reachedSum A f ss ≤ (ss.map cap).sum := by
  induction ss with
  | nil => simp [reachedSum]
  | cons s ss ih =>
    have H := ih (fun s hs => hf s (by simp [hs]))
    have h := hf s (by simp)
    simp only [reachedSum,List.map_cons,List.sum_cons]
    split <;> omega

/-- Each reached stage can be charged its own individual pathwise cap. -/
theorem budget (ss : List (Stage Cell Answer V)) (A : Cell → Answer) (padding : ℕ)
    (cap : Stage Cell Answer V → ℕ) (hcap : ∀ s ∈ ss, queryCount (localRun s A) ≤ cap s) :
    queryCount (run (chain ss) (fun _ => A) (wait A ss + padding)) ≤ (ss.map cap).sum :=
  (stopped_replay ss A padding).2.le.trans (reached_le_total A _ cap ss hcap)

/-- Soundness of each accepted certificate implies soundness of the random
stopping-time answer, independently of how stages or certificates correlate. -/
theorem first_sound (ss : List (Stage Cell Answer V)) (A : Cell → Answer) (v : V)
    (hs : ∀ s ∈ ss, ∀ z, s.cert (localRun s A) = some z → z = v) :
    ∀ z, first A ss = some z → z = v := by
  induction ss with
  | nil => simp [first]
  | cons s ss ih =>
    intro z hz
    cases h : s.cert (localRun s A) with
    | some a =>
      have az : a = z := by simpa [first,h] using hz
      exact az ▸ hs s (by simp) a h
    | none =>
      exact ih (fun s hs' => hs s (by simp [hs'])) z (by simpa [first,h] using hz)

theorem first_none_iff (ss : List (Stage Cell Answer V)) (A : Cell → Answer) :
    first A ss = none ↔ ∀ s ∈ ss, s.cert (localRun s A) = none := by
  induction ss with
  | nil => simp [first]
  | cons s ss ih =>
    cases h : s.cert (localRun s A) <;> simp [first,h,ih]

/-- The indexed charge is particularly convenient with a product tape:
only earlier coordinates decide whether to pay for coordinate `j`. -/
def earlierEmpty {k : ℕ} (certificates : Fin k → Option V) (j : Fin k) : Prop :=
  ∀ i < j, certificates i = none

private theorem earlierEmpty_succ {k : ℕ} (v : Fin (k+1) → Option V) (j : Fin k) :
    earlierEmpty v j.succ ↔ v 0 = none ∧ earlierEmpty (fun i => v i.succ) j := by
  simp [earlierEmpty,Fin.forall_fin_succ]

noncomputable def stageCharge {k : ℕ} (st : Fin k → Stage Cell Answer V)
    (A : Cell → Answer) (f : Stage Cell Answer V → ℕ) (j : Fin k) : ℕ := by
  classical
  exact if earlierEmpty (fun i => (st i).cert (localRun (st i) A)) j then f (st j) else 0

private theorem stageCharge_zero {k : ℕ} (st : Fin (k+1) → Stage Cell Answer V)
    (A : Cell → Answer) (f : Stage Cell Answer V → ℕ) :
    stageCharge st A f 0 = f (st 0) := by simp [stageCharge,earlierEmpty]

private theorem stageCharge_succ {k : ℕ} (st : Fin (k+1) → Stage Cell Answer V)
    (A : Cell → Answer) (f : Stage Cell Answer V → ℕ) (j : Fin k) :
    stageCharge st A f j.succ =
      if ((st 0).cert (localRun (st 0) A)).isSome then 0
      else stageCharge (fun i => st i.succ) A f j := by
  classical
  cases h : (st 0).cert (localRun (st 0) A) <;> simp [stageCharge,earlierEmpty_succ,h]

theorem reached_ofFn {k : ℕ} (st : Fin k → Stage Cell Answer V) (A : Cell → Answer)
    (f : Stage Cell Answer V → ℕ) :
    reachedSum A f (List.ofFn st) = ∑ j, stageCharge st A f j := by
  induction k with
  | zero => simp [reachedSum]
  | succ k ih =>
    rw [List.ofFn_succ,reachedSum,Fin.sum_univ_succ,stageCharge_zero]
    simp_rw [stageCharge_succ]
    cases h : (st 0).cert (localRun (st 0) A) <;> simp [ih]

theorem stageCharge_le {k : ℕ} (st : Fin k → Stage Cell Answer V) (A : Cell → Answer)
    (f : Stage Cell Answer V → ℕ) (j : Fin k) : stageCharge st A f j ≤ f (st j) := by
  classical
  unfold stageCharge
  split <;> omega

theorem stageCharge_zero_after_cert {k : ℕ} (st : Fin k → Stage Cell Answer V)
    (A : Cell → Answer) (f : Stage Cell Answer V → ℕ) {i j : Fin k} (hij : i < j)
    (ok : ((st i).cert (localRun (st i) A)).isSome = true) :
    stageCharge st A f j = 0 := by
  classical
  apply if_neg
  intro no
  have hi := no i hij
  simp [hi] at ok

#print axioms split_run
#print axioms observed_stopping_time
#print axioms stopped_replay
#print axioms budget
#print axioms first_sound
#print axioms first_none_iff
#print axioms reached_ofFn
#print axioms stageCharge_zero_after_cert

end Paper01.FareyStageRun
