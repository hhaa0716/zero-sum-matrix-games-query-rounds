import AdaptiveTranscript
import ExtensionCheck.HiddenSearch

/-! Compile the original history-based adjacency-list rule to a decision tree.
The tree receives a set of positive bits. Its continuation restores every
occurrence in the original ordered batch, including repeated addresses. -/
namespace Paper01.Graph.HiddenSearch.ExceptionGraph.Original

open Paper01.Adaptive

variable {Cell : Type*} [DecidableEq Cell]

def cells (h : Transcript Cell Bool) : Finset Cell := (h.flatten.map Prod.fst).toFinset
def paid (h : Transcript Cell Bool) : ℕ := (cells h).card

def respond (board : Cell → Bool) (q : List Cell) : List (Cell × Bool) :=
  q.map fun e => (e, board e)

def restoreList (q : List Cell) (yes : Finset Cell) : List (Cell × Bool) :=
  q.map fun e => (e, decide (e ∈ yes))

theorem restoreList_answers (board : Cell → Bool) (q : List Cell) :
    restoreList q (q.toFinset.filter (fun e => board e = true)) = respond board q := by
  apply List.map_congr_left
  intro x hx
  cases h : board x <;> simp [hx, h]

def compile (ask : Rule Cell Bool) (dec : Transcript Cell Bool → Finset Cell) :
    (r : ℕ) → Transcript Cell Bool → GraphTree Cell r
  | 0, h => .done (dec h)
  | r+1, h =>
    let q := ask h.length h
    .ask q.toFinset (fun yes => compile ask dec r (restoreList q yes :: h))

/-- The newly generated batches only, newest first. Appending the supplied
history to this list gives the complete history after resuming. -/
def newBatches (ask : Rule Cell Bool) (board : Cell → Bool) :
    ℕ → Transcript Cell Bool → Transcript Cell Bool
  | 0, _ => []
  | r+1, h =>
    let a := respond board (ask h.length h)
    newBatches ask board r (a :: h) ++ [a]

def extend (ask : Rule Cell Bool) (board : Cell → Bool) (r : ℕ)
    (h : Transcript Cell Bool) := newBatches ask board r h ++ h

theorem cells_append (h k : Transcript Cell Bool) : cells (h ++ k) = cells h ∪ cells k := by
  simp [cells]

theorem cells_respond (board : Cell → Bool) (q : List Cell) :
    cells [respond board q] = q.toFinset := by simp [cells, respond, List.map_map, Function.comp_def]

theorem compile_accounting (ask : Rule Cell Bool) (dec : Transcript Cell Bool → Finset Cell)
    (board : Cell → Bool) (r : ℕ) (h : Transcript Cell Bool) (seen : Finset Cell) :
    let out := (compile ask dec r h).run board seen
    out.1 + seen.card = (seen ∪ cells (newBatches ask board r h)).card ∧
      out.2 = dec (extend ask board r h) := by
  induction r generalizing h seen with
  | zero => simp [compile, GraphTree.run, newBatches, extend, cells]
  | succ r ih =>
    let q := ask h.length h
    let a := respond board q
    obtain ⟨hc, ho⟩ := ih (a :: h) (seen ∪ q.toFinset)
    have hcard : (seen ∪ q.toFinset).card = seen.card + (q.toFinset \ seen).card := by
      simpa only [Finset.union_comm, Nat.add_comm] using
        (Finset.card_sdiff_add_card q.toFinset seen).symm
    have he : seen ∪ (cells (newBatches ask board r (a :: h)) ∪ q.toFinset) =
        (seen ∪ q.toFinset) ∪ cells (newBatches ask board r (a :: h)) := by
      ac_rfl
    simp only [compile, GraphTree.run, restoreList_answers, newBatches, cells_append, cells_respond]
    constructor
    · change (q.toFinset \ seen).card + ((compile ask dec r (a :: h)).run board
          (seen ∪ q.toFinset)).1 + seen.card = _
      rw [he]
      omega
    · simpa only [extend, newBatches, List.append_assoc, List.singleton_append] using ho

omit [DecidableEq Cell] in
theorem extend_run (ask : Rule Cell Bool) (board : Cell → Bool) (r n : ℕ) :
    extend ask board r (run ask (fun _ => board) n) = run ask (fun _ => board) (n+r) := by
  induction r generalizing n with
  | zero => simp [extend, newBatches]
  | succ r ih =>
    let h := run ask (fun _ => board) n
    have he : respond board (ask h.length h) :: h = run ask (fun _ => board) (n+1) := by
      simp [h, respond, run]
    simp only [extend, newBatches, List.append_assoc, List.singleton_append]
    change newBatches ask board r (respond board (ask h.length h) :: h) ++
      (respond board (ask h.length h) :: h) = _
    rw [he]
    rw [show n + (r + 1) = (n+1) + r by omega]
    exact ih (n+1)

theorem historical_run (ask : Rule Cell Bool) (dec : Transcript Cell Bool → Finset Cell)
    (board : Cell → Bool) (b : ℕ) :
    (compile ask dec b []).run board ∅ =
      (paid (run ask (fun _ => board) b), dec (run ask (fun _ => board) b)) := by
  have he : extend ask board b [] = run ask (fun _ => board) b := by
    simpa only [run, Nat.zero_add] using extend_run ask board b 0
  have hn : newBatches ask board b [] = run ask (fun _ => board) b := by
    simpa [extend] using he
  obtain ⟨hc, ho⟩ := compile_accounting ask dec board b [] ∅
  refine Prod.ext ?_ ?_
  · simpa [paid, hn] using hc
  · simpa [he] using ho

theorem paid_le_queryCount (h : Transcript Cell Bool) : paid h ≤ queryCount h := by
  induction h with
  | nil => simp [paid, cells, queryCount]
  | cons q h ih =>
    have hcard : paid (q :: h) ≤ (q.map Prod.fst).toFinset.card + paid h := by
      simpa [paid, cells] using Finset.card_union_le (q.map Prod.fst).toFinset (cells h)
    have hq : (q.map Prod.fst).toFinset.card ≤ q.length := by
      simpa using (List.toFinset_card_le (q.map Prod.fst))
    exact hcard.trans (Nat.add_le_add hq ih)

end Paper01.Graph.HiddenSearch.ExceptionGraph.Original

namespace Paper01.Graph.HiddenSearch.ExceptionGraph.Original

open MeasureTheory Paper01.Adaptive

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

def Admissible (d : ℕ) (H : Finset C) (board : R × C → Bool) : Prop :=
  let neigh := fun c => Finset.univ.filter (fun r => board (r,c) = true)
  (∀ c, (neigh c).card = d ∨ (neigh c).card = d+1) ∧
  (∃ c ∈ H, (neigh c).card = d+1) ∧
  (∃ active : Finset R, active.card ≤ d+1 ∧ ∀ r c, board (r,c) = true → r ∈ active)

omit [Fintype C] in
theorem mark_admissible (publicRows : Finset R) (H : Finset C)
    (x : ↥(candidateCells publicRows H)) :
    Admissible publicRows.card H (bit publicRows x.val) := by
  obtain ⟨hdeg, hfull, active, hcard, hactive⟩ := input_promise publicRows H x
  exact ⟨hdeg,hfull,active,hcard.le,hactive⟩

/-- The batch rule and output decoder are chosen on the private tape before
the graph is known. All distinct entries of the actual transcript are charged. -/
theorem all_inputs_matching_lower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (publicRows : Finset R) (H : Finset C)
    (hcols : publicRows.card < Fintype.card C) (nonempty : (candidateCells publicRows H).Nonempty)
    {b : ℕ} (hb : 0 < b) (ask : Ω → Rule (R × C) Bool)
    (dec : Ω → Transcript (R × C) Bool → Finset (R × C)) (p : ℝ)
    (hc : ∀ board, Admissible publicRows.card H board →
      Integrable (fun w => (paid (run (ask w) (fun _ => board) b) : ℝ)) μ)
    (hs : ∀ board, Admissible publicRows.card H board →
      MeasurableSet {w | Maximum board (dec w (run (ask w) (fun _ => board) b))})
    (hp : ∀ board, Admissible publicRows.card H board → p ≤ μ.real
      {w | Maximum board (dec w (run (ask w) (fun _ => board) b))}) :
    ∃ board, Admissible publicRows.card H board ∧
      (((b : ℝ)+1)/(2*b))*(p * (((Fintype.card R - publicRows.card) * H.card : ℕ) : ℝ) - 1) ≤
        ∫ w, (paid (run (ask w) (fun _ => board) b) : ℝ) ∂μ := by
  let rules (w : Ω) := compile (ask w) (dec w) b []
  have hr (w : Ω) (board : R × C → Bool) :
      (rules w).run board ∅ = (paid (run (ask w) (fun _ => board) b),
        dec w (run (ask w) (fun _ => board) b)) :=
    historical_run (ask w) (dec w) board b
  have hcoin (x : ↥(candidateCells publicRows H)) :
      Admissible publicRows.card H (bit publicRows x.val) := mark_admissible publicRows H x
  obtain ⟨x,hx⟩ := appendix_L_matching_lower μ publicRows H hcols nonempty hb rules p
    (fun x => by simp only [hr]; exact hc _ (hcoin x))
    (fun x => by simp only [hr]; exact hs _ (hcoin x))
    (fun x => by simp only [hr]; exact hp _ (hcoin x))
  exact ⟨bit publicRows x.val, hcoin x, by simpa only [hr] using hx⟩

#print axioms historical_run
#print axioms all_inputs_matching_lower

end Paper01.Graph.HiddenSearch.ExceptionGraph.Original


