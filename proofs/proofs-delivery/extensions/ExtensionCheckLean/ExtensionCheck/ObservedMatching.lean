import ExtensionCheck.DegreeException

/-! Appendix L: a stopped scan returns one matching determined by the visible
columns. The same edge labels work for every admissible completion. -/
namespace Paper01.Graph.ObservedMatching

open DegreeException Finset

variable {C R : Type*} [Fintype C] [DecidableEq R]

/-- Edge i joins column col i to row row i. -/
structure Witness (C R : Type*) (k : ℕ) where
  col : Fin k → C
  row : Fin k → R

def Recorded (read : Finset C) (seen : ↥read → Finset R) {k : ℕ}
    (w : Witness C R k) : Prop :=
  Function.Injective w.col ∧ Function.Injective w.row ∧
  ∀ i, ∃ h : w.col i ∈ read, w.row i ∈ seen ⟨w.col i, h⟩

def Valid (G : C → Finset R) {k : ℕ} (w : Witness C R k) : Prop :=
  Function.Injective w.col ∧ Function.Injective w.row ∧ ∀ i, w.row i ∈ G (w.col i)

/-- The test and the chosen labels use only the recorded neighbours. -/
noncomputable def decode (read : Finset C) (seen : ↥read → Finset R) (d : ℕ) :
    Option (Witness C R (d+1)) := by
  classical
  exact if h : ∃ w : Witness C R (d+1), Recorded read seen w then some h.choose else none

omit [Fintype C] [DecidableEq R] in
theorem valid_of_agrees {read : Finset C} {seen : ↥read → Finset R} {k : ℕ}
    {w : Witness C R k} (hw : Recorded read seen w)
    (G : C → Finset R) (hG : ∀ c : ↥read, G c.val = seen c) : Valid G w := by
  refine ⟨hw.1, hw.2.1, ?_⟩
  intro i
  obtain ⟨hc, he⟩ := hw.2.2 i
  exact hG ⟨w.col i, hc⟩ ▸ he

theorem size_le_active (G : C → Finset R) {k : ℕ} (h : HasMatching G k) :
    k ≤ (univ.biUnion G).card := by
  rcases h with ⟨U, hcard, f, hf, ha⟩
  let f' (c : ↥U) : ↥(univ.biUnion G) :=
    ⟨f c, mem_biUnion.mpr ⟨c.val, mem_univ _, ha c⟩⟩
  have hinj : Function.Injective f' := fun _ _ he => hf (congrArg Subtype.val he)
  simpa [hcard] using Fintype.card_le_of_injective f' hinj

/-- The decoder has no completion argument. The existential output precedes
the quantifier over all graphs consistent with this stopped scan. -/
theorem decode_correct (read : Finset C) (seen : ↥read → Finset R) (d : ℕ)
    (hcount : d+1 ≤ read.card) (hdeg : ∀ c, d ≤ (seen c).card)
    (hfull : ∃ c, d+1 ≤ (seen c).card)
    (hactive : (univ.biUnion seen).card ≤ d+1) :
    ∃ w : Witness C R (d+1), decode read seen d = some w ∧ Recorded read seen w ∧
      ∀ G : C → Finset R, (∀ c : ↥read, G c.val = seen c) →
        (univ.biUnion G).card ≤ d+1 →
        Valid G w ∧ ∀ k, HasMatching G k → k ≤ d+1 := by
  classical
  obtain ⟨U, hU, f, hf, ha⟩ :=
    (maximum_matching_of_full_column seen d (by simpa using hcount) hdeg hfull hactive).1
  let e : Fin (d+1) ≃ ↥U := (Fintype.equivFinOfCardEq (by simpa using hU)).symm
  let w : Witness C R (d+1) := ⟨fun i => (e i).val.val, fun i => f (e i)⟩
  have hex : ∃ w : Witness C R (d+1), Recorded read seen w := by
    refine ⟨w, ?_, hf.comp e.injective, fun i => ⟨(e i).val.property, ha (e i)⟩⟩
    intro i j h
    exact e.injective (Subtype.ext (Subtype.ext h))
  refine ⟨hex.choose, by simp [decode, hex], hex.choose_spec, ?_⟩
  intro G hG hrows
  exact ⟨valid_of_agrees hex.choose_spec G hG,
    fun _ hk => (size_le_active G hk).trans hrows⟩

/-- The stopped scan of an actual board has the certified record above as
soon as a full column is visible. No assumptions on unseen column degrees
are needed for the maximality check. -/
theorem decode_read_columns (read : Finset C) (G : C → Finset R) (d : ℕ)
    (hcount : d+1 ≤ read.card) (hdeg : ∀ c : ↥read, d ≤ (G c.val).card)
    (hfull : ∃ c : ↥read, d+1 ≤ (G c.val).card)
    (hrows : (univ.biUnion G).card ≤ d+1) :
    ∃ w : Witness C R (d+1), decode read (fun c => G c.val) d = some w ∧
      Valid G w ∧ ∀ k, HasMatching G k → k ≤ d+1 := by
  have hsub : (univ.biUnion fun c : ↥read => G c.val) ⊆ univ.biUnion G := by
    intro i hi
    obtain ⟨c, _, hc⟩ := mem_biUnion.mp hi
    exact mem_biUnion.mpr ⟨c.val, mem_univ _, hc⟩
  obtain ⟨w, hw, _, h⟩ := decode_correct read (fun c => G c.val) d hcount hdeg hfull
    ((card_le_card hsub).trans hrows)
  exact ⟨w, hw, h G (fun _ => rfl) hrows⟩

/-- Square adjacency-bit specialization. Its arguments have no entries from
a column outside the scan. -/
noncomputable def decodeBits {n : ℕ} (read : Finset (Fin n))
    (bits : ↥read → Fin n → Bool) (d : ℕ) : Option (Witness (Fin n) (Fin n) (d+1)) :=
  decode read (fun j => univ.filter (fun i => bits j i = true)) d

theorem boolean_record {n d : ℕ} (read : Finset (Fin n))
    (bits : ↥read → Fin n → Bool) (hcount : d+1 ≤ read.card)
    (hdeg : ∀ c, d ≤ (univ.filter fun i => bits c i = true).card)
    (hfull : ∃ c, d+1 ≤ (univ.filter fun i => bits c i = true).card)
    (hrows : (univ.biUnion fun c => univ.filter fun i => bits c i = true).card ≤ d+1) :
    ∃ w, decodeBits read bits d = some w ∧ Function.Injective w.col ∧ Function.Injective w.row ∧
      ∀ board : Fin n → Fin n → Bool, (∀ c : ↥read, ∀ i, board i c.val = bits c i) →
        (univ.biUnion (columnNeighbors board)).card ≤ d+1 →
        (∀ i, board (w.row i) (w.col i) = true) ∧
        ∀ k, HasMatching (columnNeighbors board) k → k ≤ d+1 := by
  obtain ⟨w, hw, hrec, hall⟩ := decode_correct read
    (fun c => univ.filter fun i => bits c i = true) d hcount hdeg hfull hrows
  refine ⟨w, hw, hrec.1, hrec.2.1, ?_⟩
  intro board hagree hcap
  have hcol (j : ↥read) : columnNeighbors board j.val =
      univ.filter (fun i => bits j i = true) := by
    ext i
    simp only [columnNeighbors, mem_filter, mem_univ, true_and, hagree]
  obtain ⟨hvalid, hmax⟩ := hall (columnNeighbors board) hcol hcap
  exact ⟨fun i => (mem_filter.mp (hvalid.2.2 i)).2, hmax⟩

#print axioms boolean_record
#print axioms decode_correct
#print axioms decode_read_columns
end Paper01.Graph.ObservedMatching

