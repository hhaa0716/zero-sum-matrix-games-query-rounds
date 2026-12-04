import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Basic

/-! Fixed column degree, Appendix L. The question nodes take either one complete
column or one preselected set of complete rows. The continuation of a row-set
node has access only to the rows in that set. -/
namespace Paper01.Graph.RegularScan

open Finset

set_option linter.unusedSectionVars false

variable {R C O : Type} [Fintype R] [Fintype C] [DecidableEq R]

abbrev Board (R C : Type) := R → C → Bool

structure Record (R C : Type) where
  known : Finset R
  answer : R → C → Bool

def start : Record R C := ⟨∅, fun _ _ => false⟩

def neighbors (G : Board R C) (c : C) : Finset R :=
  univ.filter fun r => G r c = true

def active (G : Board R C) : Finset R := univ.biUnion (neighbors G)

def seen (st : Record R C) (c : C) : Finset R := st.known.filter fun r => st.answer r c = true

def Valid (G : Board R C) (st : Record R C) : Prop :=
  st.known ⊆ active G ∧ ∀ r ∈ st.known, ∀ c, st.answer r c = G r c

def fresh (st : Record R C) (reply : R → Bool) : Finset R :=
  (univ.filter fun r => reply r = true) \ st.known

def insertRows (st : Record R C) (W : Finset R) (bits : (r : W) → C → Bool) : Record R C :=
  ⟨st.known ∪ W, fun r c => if h : r ∈ W then bits ⟨r,h⟩ c else st.answer r c⟩

theorem seen_eq {G : Board R C} {st : Record R C} (hs : Valid G st) (c : C) :
    seen st c = neighbors G c ∩ st.known := by
  ext r
  simp only [seen, neighbors, mem_filter, mem_univ, true_and, mem_inter]
  constructor
  · rintro ⟨hr, he⟩
    exact ⟨(hs.2 r hr c) ▸ he, hr⟩
  · rintro ⟨he, hr⟩
    exact ⟨hr, (hs.2 r hr c).symm ▸ he⟩

theorem fresh_nonempty {G : Board R C} {st : Record R C} (hs : Valid G st)
    {d : ℕ} (reg : ∀ c, (neighbors G c).card = d) {c : C} (deficit : (seen st c).card < d) :
    (fresh st (fun r => G r c)).Nonempty := by
  rw [seen_eq hs, ← reg c] at deficit
  change ((neighbors G c) \ st.known).Nonempty
  by_contra hn
  have sub : neighbors G c ⊆ st.known := by
    intro r hr
    by_contra h
    exact hn ⟨r, mem_sdiff.mpr ⟨hr,h⟩⟩
  rw [inter_eq_left.mpr sub] at deficit
  exact (Nat.lt_irrefl _ deficit)

theorem complete_of_no_deficit {G : Board R C} {st : Record R C} (hs : Valid G st)
    {d : ℕ} (reg : ∀ c, (neighbors G c).card = d)
    (h : ¬ ∃ c, (seen st c).card < d) : active G = st.known := by
  apply Subset.antisymm _ hs.1
  intro r hr
  obtain ⟨c, _, hc⟩ := mem_biUnion.mp hr
  have hn : d ≤ (seen st c).card := Nat.le_of_not_gt (fun hlt => h ⟨c, hlt⟩)
  rw [seen_eq hs, ← reg c] at hn
  have eq := eq_of_subset_of_card_le (inter_subset_left : neighbors G c ∩ st.known ⊆ _) hn
  exact (mem_inter.mp (eq.symm ▸ hc)).2

theorem insert_spec {G : Board R C} {st : Record R C} (hs : Valid G st) (c : C) :
    let W := fresh st (fun r => G r c)
    let nxt := insertRows st W (fun r => G r.val)
    Valid G nxt ∧ nxt.known.card = st.known.card + W.card := by
  dsimp only
  let W := fresh st (fun r => G r c)
  have hdis : Disjoint st.known W := by
    exact disjoint_sdiff_self_right
  constructor
  · constructor
    · intro r hr
      rcases mem_union.mp hr with hr | hr
      · exact hs.1 hr
      · exact mem_biUnion.mpr ⟨c, mem_univ c, (mem_sdiff.mp hr).1⟩
    · intro r hr j
      by_cases h : r ∈ W
      · exact dif_pos h
      · have hold := (mem_union.mp hr).resolve_right h
        exact (dif_neg h).trans (hs.2 r hold j)
  · exact card_union_of_disjoint hdis

inductive Tree (R C O : Type) where
  | done (out : O)
  | col (c : C) (next : (R → Bool) → Tree R C O)
  | rows (W : Finset R) (next : ((r : W) → C → Bool) → Tree R C O)

structure Run (O : Type) where
  out : O
  batches : ℕ
  columns : ℕ
  rowCount : ℕ

def run (G : Board R C) : Tree R C O → Run O
  | .done result => ⟨result, 0, 0, 0⟩
  | .col c next =>
    let z := run G (next fun r => G r c)
    ⟨z.out, z.batches+1, z.columns+1, z.rowCount⟩
  | .rows W next =>
    let z := run G (next fun r => G r.val)
    ⟨z.out, z.batches+1, z.columns, z.rowCount + W.card⟩

noncomputable def scan (d : ℕ) : ℕ → Record R C → Tree R C (Record R C)
  | 0, st => .done st
  | t+1, st =>
    if h : ∃ c, (seen st c).card < d then
      .col h.choose fun colBits =>
        let W := fresh st colBits
        .rows W fun rowBits => scan d t (insertRows st W rowBits)
    else .done st

theorem scan_spec (G : Board R C) (d : ℕ) (reg : ∀ c, (neighbors G c).card = d)
    (t : ℕ) (st : Record R C) (hs : Valid G st) :
    let z := run G (scan d t st)
    Valid G z.out ∧ ((¬∃ c, (seen z.out c).card < d) ∨ st.known.card + t ≤ z.out.known.card) ∧
      z.batches ≤ 2*t ∧ z.columns ≤ t ∧ st.known.card + z.rowCount = z.out.known.card := by
  induction t generalizing st with
  | zero => exact ⟨hs, Or.inr (by simp [scan, run]), by simp [scan,run],
      by simp [scan,run], by simp [scan,run]⟩
  | succ t ih =>
    by_cases h : ∃ c, (seen st c).card < d
    · let c := h.choose
      let W := fresh st (fun r => G r c)
      let nxt := insertRows st W (fun r => G r.val)
      let z := run G (scan d t nxt)
      obtain ⟨hv, hc⟩ := insert_spec hs c
      change Valid G nxt at hv
      change nxt.known.card = st.known.card + W.card at hc
      have hp : 0 < W.card := card_pos.mpr (fresh_nonempty hs reg h.choose_spec)
      obtain ⟨hz, halt, hb, hcol, hrows⟩ := ih nxt hv
      change Valid G z.out at hz
      change (¬∃ j, (seen z.out j).card < d) ∨ nxt.known.card + t ≤ z.out.known.card at halt
      change z.batches ≤ 2*t at hb
      change z.columns ≤ t at hcol
      change nxt.known.card + z.rowCount = z.out.known.card at hrows
      simp only [scan, dif_pos h, run]
      change Valid G z.out ∧
        ((¬∃ j, (seen z.out j).card < d) ∨ st.known.card + (t+1) ≤ z.out.known.card) ∧
        z.batches + 1 + 1 ≤ 2*(t+1) ∧ z.columns + 1 ≤ t+1 ∧
        st.known.card + (z.rowCount + W.card) = z.out.known.card
      exact ⟨hz, halt.imp_right (fun hh => by omega), by omega, by omega, by omega⟩
    · simp only [scan, dif_neg h, run, Nat.add_zero]
      exact ⟨hs, Or.inl h, by omega, by omega, True.intro⟩

/-- The initial column finds all its d neighbors simultaneously.  After
k-d such pairs there is at most one active unobserved row. -/
theorem regular_scan_upper [Nonempty C] (d k : ℕ) (hd : 0 < d) (hk : d < k)
    (G : Board R C) (reg : ∀ c, (neighbors G c).card = d) (bounded : (active G).card ≤ k) :
    let z := run G (scan d (k-d) start)
    Valid G z.out ∧ ((active G) \ z.out.known).card ≤ 1 ∧
      z.batches ≤ 2*(k-d) ∧ z.columns ≤ k-d ∧ z.rowCount ≤ k ∧
      Fintype.card R * z.columns + Fintype.card C * z.rowCount ≤
        Fintype.card R * (k-d) + Fintype.card C * k := by
  let first : Record R C := start
  have hs : Valid G first := by simp [first, start, Valid]
  have all := scan_spec G d reg (k-d) first hs
  let z := run G (scan d (k-d) first)
  change Valid G z.out ∧ _ at all
  obtain ⟨hz, _, hb, hcol, hrows⟩ := all
  change _ ∧ _ ∧ z.batches ≤ _ ∧ z.columns ≤ _ ∧ z.rowCount ≤ _ ∧ _ at ⊢
  have rowBound : z.rowCount ≤ k := by
    change first.known.card + z.rowCount = z.out.known.card at hrows
    rw [show first.known.card = 0 from rfl, Nat.zero_add] at hrows
    exact hrows.trans_le ((card_le_card hz.1).trans bounded)
  refine ⟨hz, ?_, hb, hcol, rowBound, ?_⟩
  · change ((active G) \ z.out.known).card ≤ 1
    let t := k-d-1
    have ht : k-d = t+1 := by dsimp [t]; omega
    have he : ∃ c, (seen first c).card < d := by
      exact ⟨Classical.ofNonempty, by simpa [first, start, seen] using hd⟩
    let c := he.choose
    let W := fresh first (fun r => G r c)
    let nxt := insertRows first W (fun r => G r.val)
    have hnxt : Valid G nxt := (insert_spec hs c).1
    have hsize : nxt.known.card = d := by
      simpa [nxt, W, fresh, first, start, insertRows, neighbors] using reg c
    let ztail := run G (scan d t nxt)
    have hout : z.out = ztail.out := by
      dsimp only [z, ztail]
      rw [ht]
      simp only [scan, dif_pos he, run]
      rfl
    have htail := scan_spec G d reg t nxt hnxt
    obtain ⟨_, hstop | hgrow, _, _, _⟩ := htail
    · have hf : active G = z.out.known := complete_of_no_deficit hz reg (hout.symm ▸ hstop)
      simp [hf]
    · have hknown : k ≤ z.out.known.card + 1 := by
        change nxt.known.card + t ≤ ztail.out.known.card at hgrow
        rw [hsize, ← hout] at hgrow
        dsimp [t] at hgrow
        omega
      rw [card_sdiff_of_subset hz.1]
      omega
  · exact Nat.add_le_add (Nat.mul_le_mul_left _ hcol) (Nat.mul_le_mul_left _ rowBound)


#print axioms regular_scan_upper

end Paper01.Graph.RegularScan
