import Mathlib.Data.Fintype.Prod
import AdaptiveTranscript

/-! Compilation of one-batch column groups into address-list rules. The
continuation sees all the queried bits, indexed only by submitted columns. -/
namespace Paper01.Graph.ColumnBatchOriginal

open Adaptive

abbrev Board (n : ℕ) := Fin n → Fin n → Bool
abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Batch (n : ℕ) := List (Cell n × Bool)

inductive Tree (n : ℕ) (O : Type) where
  | done (out : O)
  | group (Q : Finset (Fin n)) (next : ((j : ↥Q) → Fin n → Bool) → Tree n O)

variable {n : ℕ} {O : Type}

def eval (G : Board n) : Tree n O → O
  | .done out => out
  | .group _ next => eval G (next fun j i => G i j.val)

def batches (G : Board n) : Tree n O → ℕ
  | .done _ => 0
  | .group _ next => batches G (next fun j i => G i j.val) + 1

def cost (G : Board n) : Tree n O → ℕ
  | .done _ => 0
  | .group Q next => n * Q.card + cost G (next fun j i => G i j.val)

noncomputable def addresses : Tree n O → List (Cell n)
  | .done _ => []
  | .group Q _ => (Finset.univ.product Q).toList

def bitAt (batch : Batch n) (q : Cell n) : Bool := decide ((q, true) ∈ batch)

def advance (batch : Batch n) : Tree n O → Tree n O
  | .done out => .done out
  | .group _ next => next fun j i => bitAt batch (i, j.val)

def replay (t : Tree n O) : Transcript (Cell n) Bool → Tree n O
  | [] => t
  | a :: h => advance a (replay t h)

noncomputable def ask (t : Tree n O) : Rule (Cell n) Bool :=
  fun _ h => addresses (replay t h)

def decode (t : Tree n O) (h : Transcript (Cell n) Bool) : Option O :=
  match replay t h with
  | .done out => some out
  | _ => none

def oracle (G : Board n) (_ : ℕ) (q : Cell n) : Bool := G q.1 q.2

def forward (G : Board n) : Tree n O → Tree n O
  | .done out => .done out
  | .group _ next => next fun j i => G i j.val

private theorem bitAt_answer (G : Board n) (s : List (Cell n)) (q : Cell n)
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

private theorem advance_real (G : Board n) (t : Tree n O) :
    advance ((addresses t).map fun p => (p, G p.1 p.2)) t = forward G t := by
  cases t with
  | done o => rfl
  | group Q next =>
    apply congrArg next
    funext j i
    apply bitAt_answer
    simp [addresses, j.property]

theorem replay_run_succ (G : Board n) (t : Tree n O) (r : ℕ) :
    replay t (run (ask t) (oracle G) (r+1)) = forward G (replay t (run (ask t) (oracle G) r)) := by
  simpa only [run, ask, oracle, replay] using advance_real G (replay t (run (ask t) (oracle G) r))

private theorem forward_eval (G : Board n) (t : Tree n O) :
    eval G (forward G t) = eval G t := by cases t <;> rfl

private theorem forward_batches (G : Board n) (t : Tree n O) :
    batches G (forward G t) = batches G t - 1 := by cases t <;> simp [forward, batches]

private theorem forward_cost (G : Board n) (t : Tree n O) :
    (addresses t).length + cost G (forward G t) = cost G t := by
  cases t <;> simp [forward, cost, addresses, Finset.length_toList]

theorem prefix_accounting (G : Board n) (t : Tree n O) (r : ℕ) :
    let h := run (ask t) (oracle G) r
    let rem := replay t h
    eval G rem = eval G t ∧ batches G rem = batches G t - r ∧
      queryCount h + cost G rem = cost G t := by
  dsimp only
  induction r with
  | zero => simp [run, replay, queryCount]
  | succ r ih =>
    rw [replay_run_succ, forward_eval, forward_batches, queryCount_succ]
    have step := forward_cost G (replay t (run (ask t) (oracle G) r))
    change _ ∧ _ ∧ (addresses _).length + _ + _ = _
    exact ⟨ih.1, by omega, by omega⟩

/-- Every sufficiently long horizon returns the tree value and charges
exactly one entry for each submitted address, including any repeats. -/
theorem compiled (G : Board n) (t : Tree n O) (rounds : ℕ) (hr : batches G t ≤ rounds) :
    let h := run (ask t) (oracle G) rounds
    decode t h = some (eval G t) ∧ queryCount h = cost G t := by
  let h := run (ask t) (oracle G) rounds
  obtain ⟨he, hb, hc⟩ := prefix_accounting G t rounds
  change eval G (replay t h) = _ at he
  change batches G (replay t h) = _ at hb
  change queryCount h + cost G (replay t h) = _ at hc
  change decode t h = _ ∧ _
  have hz : batches G (replay t h) = 0 := hb.trans (Nat.sub_eq_zero_of_le hr)
  unfold decode
  cases hrem : replay t h with
  | done o =>
    rw [hrem] at he hc
    exact ⟨congrArg some he, by simpa [cost] using hc⟩
  | group Q next => simp [hrem, batches] at hz

#print axioms compiled
end Paper01.Graph.ColumnBatchOriginal
