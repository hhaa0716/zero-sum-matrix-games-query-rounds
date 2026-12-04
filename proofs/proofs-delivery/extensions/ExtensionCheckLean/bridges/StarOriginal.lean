import ExtensionCheck.StarSquare
import AdaptiveTranscript

/-! A line-query decision tree as an address-list rule in the paper's
original transcript model. Empty batches pad completed branches. -/

namespace Paper01.StarForest.Original
open Adaptive
open LineTree

set_option linter.unusedSectionVars false

variable {R C O : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

abbrev Cell (R C : Type) := R × C
abbrev Batch (R C : Type) := List (Cell R C × Bool)

noncomputable def addresses : LineTree R C O → List (Cell R C)
  | .done _ => []
  | .col c _ => Finset.univ.toList.map (fun r => (r, c))
  | .row r _ => Finset.univ.toList.map (fun c => (r, c))

def bitAt (batch : Batch R C) (q : Cell R C) : Bool := decide ((q, true) ∈ batch)

def advance (batch : Batch R C) : LineTree R C O → LineTree R C O
  | .done o => .done o
  | .col c next => next fun r => bitAt batch (r, c)
  | .row r next => next fun c => bitAt batch (r, c)

/-- Newest batches come first in the historical transcript. -/
def replay (t : LineTree R C O) : Transcript (Cell R C) Bool → LineTree R C O
  | [] => t
  | a :: h => advance a (replay t h)

noncomputable def ask (t : LineTree R C O) : Rule (Cell R C) Bool :=
  fun _ h => addresses (replay t h)

def decoder (t : LineTree R C O) (h : Transcript (Cell R C) Bool) : Option O :=
  match replay t h with
  | .done o => some o
  | _ => none

def oracle (G : Board R C) (_ : ℕ) (q : Cell R C) : Bool := G q.1 q.2

def forward (G : Board R C) : LineTree R C O → LineTree R C O
  | .done o => .done o
  | .col c next => next (fun r => G r c)
  | .row r next => next (G r)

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

private theorem advance_real (G : Board R C) (t : LineTree R C O) :
    advance ((addresses t).map fun p => (p, G p.1 p.2)) t = forward G t := by
  cases t with
  | done o => rfl
  | col c next =>
    apply congrArg next
    funext r
    apply bitAt_answer
    exact List.mem_map.mpr ⟨r, by simp, rfl⟩
  | row r next =>
    apply congrArg next
    funext c
    apply bitAt_answer
    exact List.mem_map.mpr ⟨c, by simp, rfl⟩

theorem replay_run_succ (G : Board R C) (t : LineTree R C O) (n : ℕ) :
    replay t (run (ask t) (oracle G) (n+1)) = forward G (replay t (run (ask t) (oracle G) n)) := by
  simpa only [run, ask, oracle, replay] using advance_real G (replay t (run (ask t) (oracle G) n))

private theorem forward_eval (G : Board R C) (t : LineTree R C O) :
    eval G (forward G t) = eval G t := by cases t <;> rfl

private theorem forward_batches (G : Board R C) (t : LineTree R C O) :
    batches G (forward G t) = batches G t - 1 := by
  cases t <;> simp [forward, batches]

private theorem forward_queries (G : Board R C) (t : LineTree R C O) :
    (addresses t).length + queries G (forward G t) = queries G t := by
  cases t <;> simp [forward, queries, addresses, Finset.length_toList, Nat.add_comm]

theorem prefix_accounting (G : Board R C) (t : LineTree R C O) (n : ℕ) :
    let h := run (ask t) (oracle G) n
    let rem := replay t h
    eval G rem = eval G t ∧ batches G rem = batches G t - n ∧
      queryCount h + queries G rem = queries G t := by
  dsimp only
  induction n with
  | zero => simp [run, replay, queryCount]
  | succ n ih =>
    rw [replay_run_succ, forward_eval, forward_batches, queryCount_succ]
    have cost := forward_queries G (replay t (run (ask t) (oracle G) n))
    change _ ∧ _ ∧ (addresses _).length + _ + _ = _
    exact ⟨ih.1, by omega, by omega⟩

/-- Every sufficient fixed horizon yields the same output and **exactly**
the total address-list length of the specialized line scanner. -/
theorem compiled_rule_correct (G : Board R C) (t : LineTree R C O) (n : ℕ)
    (hn : batches G t ≤ n) :
    let h := run (ask t) (oracle G) n
    decoder t h = some (eval G t) ∧ queryCount h = queries G t := by
  let h := run (ask t) (oracle G) n
  obtain ⟨he, hb, hc⟩ := prefix_accounting G t n
  change eval G (replay t h) = _ at he
  change batches G (replay t h) = _ at hb
  change queryCount h + queries G (replay t h) = _ at hc
  change decoder t h = _ ∧ _
  have hz : batches G (replay t h) = 0 := hb.trans (Nat.sub_eq_zero_of_le hn)
  unfold decoder
  cases hrem : replay t h with
  | done o =>
    rw [hrem] at he hc
    exact ⟨congrArg some he, by simpa [queries] using hc⟩
  | col c next => simp [hrem, batches] at hz
  | row r next => simp [hrem, batches] at hz

/-- Appendix L's two fixed-centre upper bounds in the original entry-list
protocol. The two rules and the two record-only decoders precede all boards.
Both fees are bounded on arbitrary Boolean inputs. -/
theorem adjacency_original (n k : ℕ) (hk : 2 ≤ k) :
    let V := Fin (n+1)
    ∃ (qs qw : Rule (Cell V V) Bool)
      (ds : Transcript (Cell V V) Bool → Option ℕ)
      (dw : Transcript (Cell V V) Bool → Option (Finset V × (V → V))),
    (∀ G : Square n, (∀ c, (Finset.univ.filter fun r => G r c = true).card = 1) →
      (live G).card ≤ k →
      ∃ (m : ℕ) (x : Finset V × (V → V)),
        ds (run qs (oracle G) (2*k-2)) = some m ∧ HasMaximumSize G m ∧
        dw (run qw (oracle G) (2*k-1)) = some x ∧ Maximum G x.1 x.2) ∧
    ∀ G : Square n,
      queryCount (run qs (oracle G) (2*k-2)) ≤ (2*k-2)*(n+1) ∧
      queryCount (run qw (oracle G) (2*k-1)) ≤ (2*k-1)*(n+1) := by
  obtain ⟨size, witness, hsol, hcap⟩ := adjacency_upper n k hk
  refine ⟨ask size, ask witness, decoder size, decoder witness, ?_, ?_⟩
  · intro G hdeg hc
    obtain ⟨bs, bw, _⟩ := hcap G
    obtain ⟨hs, hw⟩ := hsol G hdeg hc
    exact ⟨_, _, (compiled_rule_correct G size _ bs).1, hs,
      (compiled_rule_correct G witness _ bw).1, hw⟩
  · intro G
    obtain ⟨bs, bw, cs, cw⟩ := hcap G
    exact ⟨(compiled_rule_correct G size _ bs).2.le.trans cs,
      (compiled_rule_correct G witness _ bw).2.le.trans cw⟩

#print axioms compiled_rule_correct
#print axioms adjacency_original

end Paper01.StarForest.Original
