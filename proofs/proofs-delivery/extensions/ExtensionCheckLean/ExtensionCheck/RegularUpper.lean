import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card

/-! Appendix L, fixed column degree. Complete a recorded subgraph whose
remaining edges use at most one additional row, then decode a maximum
matching with at most one further full-column batch. -/
namespace Paper01.Graph.RegularUpper
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
variable {R C V : Type}

abbrev Candidate (C V : Type) := Finset C × (C → V)

def Legal (edge : C → V → Prop) (w : Candidate C V) : Prop :=
  (∀ j ∈ w.1, edge j (w.2 j)) ∧ Set.InjOn w.2 (↑w.1 : Set C)

def Maximum (edge : C → V → Prop) (w : Candidate C V) : Prop :=
  Legal edge w ∧ ∀ u, Legal edge u → u.1.card ≤ w.1.card

theorem exists_maximum [Fintype C] [Inhabited V] (edge : C → V → Prop) :
    ∃ w, Maximum edge w := by
  classical
  let choices := (univ : Finset C).powerset.filter
    (fun s => ∃ f : C → V, Legal edge (s, f))
  have hempty : (∅ : Finset C) ∈ choices := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), fun _ => default, ?_⟩
    simp [Legal]
  obtain ⟨s, hs, hbest⟩ := exists_max_image choices Finset.card ⟨_, hempty⟩
  obtain ⟨f, hf⟩ := (mem_filter.mp hs).2
  refine ⟨(s,f), hf, ?_⟩
  rintro ⟨t,g⟩ hg
  exact hbest t (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), g, hg⟩)

/-- A new vertex represents the remaining unnamed active row. -/
def virtual (obs : C → Finset R) (d : ℕ) (j : C) : Option R → Prop
  | some r => r ∈ obs j
  | none => (obs j).card < d

def Holds (G : R → C → Bool) (K : Finset R) (obs : C → Finset R) :=
  ∀ j r, r ∈ obs j ↔ r ∈ K ∧ G r j = true

def Single (G : R → C → Bool) (K : Finset R) :=
  ∀ {r u : R} {a b : C}, r ∉ K → u ∉ K → G r a = true → G u b = true → r = u

variable [Fintype R] [DecidableEq R]

def neighbors (G : R → C → Bool) (j : C) : Finset R :=
  univ.filter fun r => G r j = true

def Degree (G : R → C → Bool) (d : ℕ) := ∀ j, (neighbors G j).card = d

theorem deficient_iff {G : R → C → Bool} {K : Finset R} {obs : C → Finset R}
    {d : ℕ} (h : Holds G K obs) (hd : Degree G d) (j : C) :
    (obs j).card < d ↔ ∃ r ∉ K, G r j = true := by
  have sub : obs j ⊆ neighbors G j := fun r hr =>
    mem_filter.mpr ⟨mem_univ _, ((h j r).1 hr).2⟩
  rw [← hd j]
  constructor
  · intro hl
    obtain ⟨r, hr, hs⟩ := exists_mem_notMem_of_card_lt_card hl
    have he := (mem_filter.mp hr).2
    exact ⟨r, fun hm => hs ((h j r).2 ⟨hm, he⟩), he⟩
  · rintro ⟨r, hn, he⟩
    exact card_lt_card ((ssubset_iff_of_subset sub).2
      ⟨r, mem_filter.mpr ⟨mem_univ _, he⟩, fun hs => hn ((h j r).1 hs).1⟩)

def compress (K : Finset R) (r : R) : Option R := if r ∈ K then some r else none

theorem compress_legal {G : R → C → Bool} {K : Finset R} {obs : C → Finset R}
    {d : ℕ} (h : Holds G K obs) (hd : Degree G d) (hu : Single G K)
    {w : Candidate C R} (hw : Legal (fun j r => G r j = true) w) :
    Legal (virtual obs d) (w.1, fun j => compress K (w.2 j)) := by
  constructor
  · intro j hj
    by_cases hk : w.2 j ∈ K
    · simpa [compress, hk, virtual] using (h j _).2 ⟨hk, hw.1 j hj⟩
    · simpa [compress, hk, virtual] using (deficient_iff h hd j).2 ⟨_, hk, hw.1 j hj⟩
  · intro a ha b hb he
    apply hw.2 ha hb
    by_cases h₁ : w.2 a ∈ K <;> by_cases h₂ : w.2 b ∈ K
    · simpa [compress, h₁, h₂] using he
    · simp [compress, h₁, h₂] at he
    · simp [compress, h₁, h₂] at he
    · exact hu h₁ h₂ (hw.1 a ha) (hw.1 b hb)

variable [Inhabited R]

noncomputable def query (w : Candidate C (Option R)) : Option C :=
  if h : ∃ j ∈ w.1, w.2 j = none then some h.choose else none

noncomputable def readMissing (K : Finset R) (bits : R → Bool) : R :=
  if h : ∃ r ∉ K, bits r = true then h.choose else default

def replies (G : R → C → Bool) : Option C → R → Bool
  | some j, r => G r j
  | none, _ => false

noncomputable def decode (K : Finset R) (w : Candidate C (Option R)) (bits : R → Bool) :
    Candidate C R := (w.1, fun j => (w.2 j).getD (readMissing K bits))

theorem decoded_legal {G : R → C → Bool} {K : Finset R} {obs : C → Finset R}
    {d : ℕ} (h : Holds G K obs) (hd : Degree G d) (hu : Single G K)
    {w : Candidate C (Option R)} (hw : Legal (virtual obs d) w) :
    Legal (fun j r => G r j = true) (decode K w (replies G (query w))) := by
  let missing := readMissing K (replies G (query w))
  have find (j : C) (hj : j ∈ w.1) (hj0 : w.2 j = none) :
      missing ∉ K ∧ G missing j = true := by
    let H : ∃ q ∈ w.1, w.2 q = none := ⟨j, hj, hj0⟩
    have hq := hw.1 H.choose H.choose_spec.1
    rw [H.choose_spec.2] at hq
    have hq' := (deficient_iff h hd H.choose).1 hq
    have hm : missing ∉ K ∧ G missing H.choose = true := by
      simpa [missing, query, H, replies, readMissing, hq'] using hq'.choose_spec
    obtain ⟨r, hr, hed⟩ := (deficient_iff h hd j).1 (by simpa [hj0, virtual] using hw.1 j hj)
    exact ⟨hm.1, (hu hm.1 hr hm.2 hed) ▸ hed⟩
  have row (j : C) : (decode K w (replies G (query w))).2 j = (w.2 j).getD missing := rfl
  have inv (j : C) (hj : j ∈ w.1) :
      compress K ((w.2 j).getD missing) = w.2 j := by
    cases hv : w.2 j with
    | none => simp [compress, (find j hj hv).1]
    | some r =>
      have hr : r ∈ obs j := by simpa [hv, virtual] using hw.1 j hj
      simp [compress, ((h j r).1 hr).1]
  constructor
  · intro j hj
    rw [row]
    cases hv : w.2 j with
    | none => exact (find j hj hv).2
    | some r =>
      have hr : r ∈ obs j := by simpa [hv, virtual] using hw.1 j hj
      exact ((h j r).1 hr).2
  · intro a ha b hb he
    apply hw.2 ha hb
    rw [← inv a ha, ← inv b hb]
    exact congrArg (compress K) he

variable [Fintype C]

theorem single_of_card {G : R → C → Bool} {K : Finset R}
    (bound : ((univ.biUnion (neighbors G)) \ K).card ≤ 1) : Single G K := by
  intro r u a b hr hu hra hub
  apply (card_le_one.mp bound)
  · exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨a, mem_univ _, mem_filter.mpr ⟨mem_univ _, hra⟩⟩, hr⟩
  · exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨b, mem_univ _, mem_filter.mpr ⟨mem_univ _, hub⟩⟩, hu⟩

/-- The output plan, including the potential final column, is independent
of the true graph. The decoder sees precisely the bits from that column. -/
structure Plan (R C : Type) where
  size : ℕ
  ask : Option C
  output : (R → Bool) → Candidate C R

noncomputable def terminalPlan (K : Finset R) (obs : C → Finset R) (d : ℕ) : Plan R C :=
  let w := (exists_maximum (virtual obs d)).choose
  ⟨w.1.card, query w, decode K w⟩

theorem terminal_correct (K : Finset R) (obs : C → Finset R) (d : ℕ) :
    ∀ G : R → C → Bool, Holds G K obs → Degree G d →
    ((univ.biUnion (neighbors G)) \ K).card ≤ 1 →
    let p := terminalPlan K obs d
    Maximum (fun j r => G r j = true) (p.output (replies G p.ask)) ∧
      (p.output (replies G p.ask)).1.card = p.size := by
  intro G h hd hc
  let w := (exists_maximum (virtual obs d)).choose
  have hw : Maximum (virtual obs d) w := (exists_maximum _).choose_spec
  have hu : Single G K := single_of_card hc
  refine ⟨⟨decoded_legal h hd hu hw.1, ?_⟩, rfl⟩
  intro u hul
  exact hw.2 _ (compress_legal h hd hu hul)

#print axioms terminal_correct
end Paper01.Graph.RegularUpper

