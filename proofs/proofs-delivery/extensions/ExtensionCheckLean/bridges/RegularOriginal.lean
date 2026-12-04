import ExtensionCheck.RegularEndToEnd
import AdaptiveTranscript
import Mathlib.Data.Finset.Prod

/-! Compile one-column and selected-row-set requests to the original
batch protocol. A row set is fixed when its entire address list is issued. -/
namespace Paper01.Graph.RegularOriginal

open RegularScan RegularEndToEnd RegularUpper

set_option linter.unusedSectionVars false

variable {R C O : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

abbrev Cell (R C : Type) := R × C
abbrev Batch (R C : Type) := List (Cell R C × Bool)

noncomputable def addresses : Tree R C O → List (Cell R C)
  | .done _ => []
  | .col c _ => Finset.univ.toList.map (fun r => (r, c))
  | .rows W _ => (W.product (Finset.univ : Finset C)).toList

def bitAt (batch : Batch R C) (q : Cell R C) : Bool := decide ((q, true) ∈ batch)

def advance (batch : Batch R C) : Tree R C O → Tree R C O
  | .done o => .done o
  | .col c next => next fun r => bitAt batch (r, c)
  | .rows _ next => next fun r c => bitAt batch (r.val, c)

def replay (tree : Tree R C O) : Adaptive.Transcript (Cell R C) Bool → Tree R C O
  | [] => tree
  | batch :: history => advance batch (replay tree history)

noncomputable def ask (tree : Tree R C O) : Adaptive.Rule (Cell R C) Bool :=
  fun _ history => addresses (replay tree history)

def decoder (tree : Tree R C O) (history : Adaptive.Transcript (Cell R C) Bool) : Option O :=
  match replay tree history with
  | .done out => some out
  | _ => none

def oracle (G : Board R C) (_ : ℕ) (q : Cell R C) := G q.1 q.2

def forward (G : Board R C) : Tree R C O → Tree R C O
  | .done o => .done o
  | .col c next => next fun r => G r c
  | .rows _ next => next fun r => G r.val

private theorem bitAt_answer (G : Board R C) (s : List (Cell R C)) (q : Cell R C)
    (hq : q ∈ s) : bitAt (s.map (fun p => (p, G p.1 p.2))) q = G q.1 q.2 := by
  have hmem : (q, true) ∈ s.map (fun p => (p, G p.1 p.2)) ↔ G q.1 q.2 = true := by
    constructor
    · intro hm
      obtain ⟨p, _, hp⟩ := List.mem_map.mp hm
      have he : p = q := congrArg Prod.fst hp
      subst p
      exact congrArg Prod.snd hp
    · intro he
      exact List.mem_map.mpr ⟨q, hq, by simp [he]⟩
  cases he : G q.1 q.2 <;> simp [bitAt, hmem, he]

private theorem advance_real (G : Board R C) (t : Tree R C O) :
    advance ((addresses t).map fun p => (p, G p.1 p.2)) t = forward G t := by
  cases t with
  | done => rfl
  | col c next =>
    apply congrArg next
    funext r
    apply bitAt_answer
    exact List.mem_map.mpr ⟨r, by simp, rfl⟩
  | rows W next =>
    apply congrArg next
    funext r c
    apply bitAt_answer
    exact Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨r.property, Finset.mem_univ _⟩)

theorem replay_run_succ (G : Board R C) (t : Tree R C O) (n : ℕ) :
    replay t (Adaptive.run (ask t) (oracle G) (n+1)) =
      forward G (replay t (Adaptive.run (ask t) (oracle G) n)) := by
  simpa only [Adaptive.run, ask, oracle, replay] using
    advance_real G (replay t (Adaptive.run (ask t) (oracle G) n))

private theorem forward_out (G : Board R C) (t : Tree R C O) :
    (run G (forward G t)).out = (run G t).out := by cases t <;> rfl

private theorem forward_batches (G : Board R C) (t : Tree R C O) :
    (run G (forward G t)).batches = (run G t).batches - 1 := by
  cases t <;> simp [forward, run]

private theorem forward_paid (G : Board R C) (t : Tree R C O) :
    (addresses t).length + paid (run G (forward G t)) R C = paid (run G t) R C := by
  cases t <;> simp [forward, run, addresses, paid, Finset.length_toList, Nat.mul_add,
    Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

theorem prefix_accounting (G : Board R C) (tree : Tree R C O) (n : ℕ) :
    let h := Adaptive.run (ask tree) (oracle G) n
    let rem := run G (replay tree h)
    let original := run G tree
    rem.out = original.out ∧ rem.batches = original.batches - n ∧
      Adaptive.queryCount h + paid rem R C = paid original R C := by
  dsimp only
  induction n with
  | zero => simp [Adaptive.run, replay, Adaptive.queryCount]
  | succ n ih =>
    rw [replay_run_succ, forward_out, forward_batches, Adaptive.queryCount_succ]
    have cost := forward_paid G (replay tree (Adaptive.run (ask tree) (oracle G) n))
    change _ ∧ _ ∧ (addresses _).length + _ + _ = _
    exact ⟨ih.1, by omega, by omega⟩

theorem compiled_rule_correct (G : Board R C) (t : Tree R C O) (n : ℕ)
    (hn : (run G t).batches ≤ n) :
    let h := Adaptive.run (ask t) (oracle G) n
    decoder t h = some (run G t).out ∧ Adaptive.queryCount h = paid (run G t) R C := by
  let h := Adaptive.run (ask t) (oracle G) n
  obtain ⟨he, hb, hc⟩ := prefix_accounting G t n
  change (run G (replay t h)).out = _ at he
  change (run G (replay t h)).batches = _ at hb
  change Adaptive.queryCount h + paid (run G (replay t h)) R C = _ at hc
  change decoder t h = _ ∧ _
  have hz : (run G (replay t h)).batches = 0 := hb.trans (Nat.sub_eq_zero_of_le hn)
  unfold decoder
  cases ht : replay t h with
  | done o =>
    rw [ht] at he hc
    exact ⟨congrArg some he, by simpa [run, paid] using hc⟩
  | col c next => simp [ht, run] at hz
  | rows W next => simp [ht, run] at hz

/-- The input-independent capped historical rules solve the size and witness
tasks at the two claimed horizons. Both caps hold even on non-promised boards. -/
theorem fixed_degree_original [Inhabited R] [Nonempty C] (d k : ℕ) (hd : 0 < d) (hk : d < k) :
    let rounds := 2*(k-d)
    let sizeCap := Fintype.card R*(k-d) + Fintype.card C*k
    let witnessCap := Fintype.card R*(k-d+1) + Fintype.card C*k
    ∃ (qs qw : Adaptive.Rule (Cell R C) Bool)
      (ds : Adaptive.Transcript (Cell R C) Bool → Option ℕ)
      (dw : Adaptive.Transcript (Cell R C) Bool → Option (Candidate C R)),
    (∀ G : Board R C, Degree G d → (active G).card ≤ k →
      ∃ w : Candidate C R, Maximum (fun j r => G r j = true) w ∧
        ds (Adaptive.run qs (oracle G) rounds) = some w.1.card ∧
        dw (Adaptive.run qw (oracle G) (rounds+1)) = some w) ∧
    ∀ G : Board R C,
      Adaptive.queryCount (Adaptive.run qs (oracle G) rounds) ≤ sizeCap ∧
      Adaptive.queryCount (Adaptive.run qw (oracle G) (rounds+1)) ≤ witnessCap := by
  let size : Tree R C ℕ := sizeRule d k
  let witness : Tree R C (Candidate C R) := witnessRule d k
  refine ⟨Adaptive.capped (ask size) (Fintype.card R*(k-d) + Fintype.card C*k),
    Adaptive.capped (ask witness) (Fintype.card R*(k-d+1) + Fintype.card C*k),
    decoder size, decoder witness, ?_, ?_⟩
  · intro G hreg hcap
    obtain ⟨legal, equalSize, hs, hw, cs, cw⟩ := fixed_degree_upper d k hd hk G hreg hcap
    obtain ⟨ds, es⟩ := compiled_rule_correct G size _ hs
    obtain ⟨dw, ew⟩ := compiled_rule_correct G witness _ hw
    refine ⟨(run G witness).out, legal, ?_, ?_⟩
    · rw [Adaptive.capped_run_eq_when_affordable _ _ _ _ (es.le.trans cs)]
      exact ds.trans (congrArg some equalSize.symm)
    · rwa [Adaptive.capped_run_eq_when_affordable _ _ _ _ (ew.le.trans cw)]
  · intro G
    exact ⟨Adaptive.capped_budget _ _ _ _, Adaptive.capped_budget _ _ _ _⟩

#print axioms compiled_rule_correct
#print axioms fixed_degree_original

end Paper01.Graph.RegularOriginal

