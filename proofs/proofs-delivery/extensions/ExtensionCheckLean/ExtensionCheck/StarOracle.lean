import ExtensionCheck.StarMatching
import Mathlib.Data.Fintype.Card

/-! A decision tree asks for all bits of a selected line in a single batch.
The continuation receives only that line's answers. -/
namespace Paper01.StarForest

open Finset

set_option linter.unusedSectionVars false

variable {R C O : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
variable [Inhabited R] [Inhabited C]

inductive LineTree (R C O : Type) where
  | done (out : O)
  | col (c : C) (next : (R → Bool) → LineTree R C O)
  | row (r : R) (next : (C → Bool) → LineTree R C O)

namespace LineTree
def eval (G : Board R C) : LineTree R C O → O
  | .done out => out
  | .col c next => eval G (next fun r => G r c)
  | .row r next => eval G (next (G r))

def batches (G : Board R C) : LineTree R C O → ℕ
  | .done _ => 0
  | .col c next => batches G (next fun r => G r c) + 1
  | .row r next => batches G (next (G r)) + 1

/-- Counts every cell requested, including any repetitions. -/
def queries (G : Board R C) : LineTree R C O → ℕ
  | .done _ => 0
  | .col c next => queries G (next fun r => G r c) + Fintype.card R
  | .row r next => queries G (next (G r)) + Fintype.card C

theorem queries_le (G : Board R C) (t : LineTree R C O) :
    queries G t ≤ batches G t * max (Fintype.card R) (Fintype.card C) := by
  induction t with
  | done => simp [queries, batches]
  | col c next ih =>
    simp only [queries, batches, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (ih _) (le_max_left _ _)
  | row r next ih =>
    simp only [queries, batches, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (ih _) (le_max_right _ _)
end LineTree

/-- Choose a remaining label before seeing either line's replies. -/
noncomputable def gather (cont : State R C → LineTree R C O) :
    ℕ → State R C → LineTree R C O
  | 0, st => cont st
  | t+1, st =>
    if h : st.remaining.Nonempty then
      let c := h.choose
      .col c fun bits =>
        let r := decodeColumn bits
        .row r fun rowBits => gather cont t (remember st r c rowBits)
    else cont st

noncomputable def sizeOutput (st : State R C) : ℕ :=
  st.found.card + if st.remaining.Nonempty then 1 else 0

noncomputable def witnessOutput (st : State R C) : LineTree R C (Finset R × (R → C)) :=
  if h : st.remaining.Nonempty then
    let c := h.choose
    .col c fun bits =>
      let r := decodeColumn bits
      .done (insert r st.found, Function.update st.mate r c)
  else .done (st.found, st.mate)

noncomputable def sizeRule (k : ℕ) : LineTree R C ℕ :=
  gather (fun st => .done (sizeOutput st)) (k-1) emptyState

noncomputable def witnessRule (k : ℕ) : LineTree R C (Finset R × (R → C)) :=
  gather witnessOutput (k-1) emptyState

theorem gather_batches (G : Board R C) (cont : State R C → LineTree R C O)
    (b : ℕ) (hb : ∀ st, LineTree.batches G (cont st) ≤ b) (t : ℕ) (st : State R C) :
    LineTree.batches G (gather cont t st) ≤ 2*t + b := by
  induction t generalizing st with
  | zero => simpa [gather] using hb st
  | succ t ih =>
    by_cases h : st.remaining.Nonempty
    · simp only [gather, dif_pos h, LineTree.batches]
      have H := ih (remember st (decodeColumn (fun r => G r h.choose)) h.choose
        (G (decodeColumn (fun r => G r h.choose))))
      omega
    · simp only [gather, dif_neg h]
      exact (hb st).trans (by omega)

/-- A proof-side description of the record on a graph satisfying its promise. -/
noncomputable def scanned (G : Board R C) (owner : C → R) : ℕ → State R C → State R C
  | 0, st => st
  | t+1, st =>
    if h : st.remaining.Nonempty then
      let c := h.choose
      scanned G owner t (remember st (owner c) c (G (owner c)))
    else st

theorem gather_eval {G : Board R C} {owner : C → R} (hG : Represents G owner)
    (cont : State R C → LineTree R C O) (t : ℕ) (st : State R C) :
    LineTree.eval G (gather cont t st) = LineTree.eval G (cont (scanned G owner t st)) := by
  induction t generalizing st with
  | zero => rfl
  | succ t ih =>
    by_cases h : st.remaining.Nonempty
    · simp only [gather, scanned, dif_pos h, LineTree.eval, decodeColumn_correct hG]
      exact ih _
    · simp [gather, scanned, h]

theorem scanned_spec {G : Board R C} {owner : C → R} (hG : Represents G owner)
    (t : ℕ) (st : State R C) (hs : Tracks owner st) :
    let final := scanned G owner t st
    Tracks owner final ∧
      (¬final.remaining.Nonempty ∨ st.found.card + t ≤ final.found.card) := by
  induction t generalizing st with
  | zero => exact ⟨hs, Or.inr (by simp [scanned])⟩
  | succ t ih =>
    by_cases h : st.remaining.Nonempty
    · simp only [scanned, dif_pos h]
      obtain ⟨ht, he | hn⟩ := ih _ (tracks_remember hG hs h.choose)
      · exact ⟨ht, Or.inl he⟩
      · refine ⟨ht, Or.inr ?_⟩
        have hf := (hs.2 h.choose).1 h.choose_spec
        rw [show (remember st (owner h.choose) h.choose (G (owner h.choose))).found.card =
            st.found.card + 1 from card_insert_of_notMem hf] at hn
        omega
    · exact ⟨by simpa [scanned, h] using hs, Or.inl (by simp [scanned, h])⟩

theorem output_spec {G : Board R C} {owner : C → R} (hG : Represents G owner)
    {st : State R C} (hs : Tracks owner st) {k : ℕ}
    (hk : (active owner).card ≤ k)
    (hr : ¬st.remaining.Nonempty ∨ k ≤ st.found.card + 1) :
    sizeOutput st = (active owner).card ∧
    let out := LineTree.eval G (witnessOutput st)
    Maximum G out.1 out.2 := by
  by_cases h : st.remaining.Nonempty
  · have hcount := hr.resolve_left (not_not_intro h)
    have hall := complete_of_one hs hk hcount h.choose_spec
    have hn := (hs.2 h.choose).1 h.choose_spec
    constructor
    · simpa [sizeOutput, h, card_insert_of_notMem hn] using congrArg Finset.card hall
    · simp only [witnessOutput, dif_pos h, LineTree.eval, decodeColumn_correct hG]
      exact maximum_of_all hG (tracks_remember hG hs h.choose).1 hall
  · have hall := complete_of_empty hs h
    constructor
    · simp [sizeOutput, h, hall]
    · simpa [witnessOutput, h, LineTree.eval] using maximum_of_all hG hs.1 hall

/-- Both deterministic algorithms for arbitrary nonempty finite sides.
The rules are chosen before the adjacency bits; the size and matching bounds
use the full cost of every line, also when it overlaps earlier lines. -/
theorem fixed_centres_upper (k : ℕ) (hkpos : 1 ≤ k) :
    (∀ (G : Board R C) (owner : C → R), Represents G owner → (active owner).card ≤ k →
      LineTree.eval G (sizeRule k) = (active owner).card ∧
      let out := LineTree.eval G (witnessRule k)
      Maximum G out.1 out.2) ∧
    (∀ G : Board R C, LineTree.batches G (sizeRule k) ≤ 2*(k-1) ∧
      LineTree.batches G (witnessRule k) ≤ 2*(k-1)+1 ∧
      LineTree.queries G (sizeRule k) ≤ 2*(k-1)*max (Fintype.card R) (Fintype.card C) ∧
      LineTree.queries G (witnessRule k) ≤
        (2*(k-1)+1)*max (Fintype.card R) (Fintype.card C)) := by
  constructor
  · intro G owner hG hk
    obtain ⟨ht, hr⟩ := scanned_spec hG (k-1) emptyState (tracks_empty owner)
    have h := output_spec hG ht hk (hr.imp_right (fun h => by
      rw [show (emptyState : State R C).found.card = 0 from rfl, Nat.zero_add] at h
      omega))
    simpa only [sizeRule, witnessRule, gather_eval hG, LineTree.eval] using h
  · intro G
    have hsize : LineTree.batches G (sizeRule k) ≤ 2*(k-1) := by
      simpa [sizeRule] using gather_batches G (fun st => .done (sizeOutput st)) 0
        (fun _ => le_rfl) (k-1) emptyState
    have hlast : ∀ st : State R C, LineTree.batches G (witnessOutput st) ≤ 1 := by
      intro st
      by_cases h : st.remaining.Nonempty <;> simp [witnessOutput, h, LineTree.batches]
    have hw := gather_batches G witnessOutput 1 hlast (k-1) emptyState
    exact ⟨hsize, hw, (LineTree.queries_le G _).trans (Nat.mul_le_mul_right _ hsize),
      (LineTree.queries_le G _).trans (Nat.mul_le_mul_right _ hw)⟩

end Paper01.StarForest


