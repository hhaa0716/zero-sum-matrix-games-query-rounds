import ExtensionCheck.StarMatching
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card

/-! Appendix L. Add universal rows and copies of a fixed public column to a
degree-one bipartite graph. New rows and columns have the same index type. -/
namespace Paper01.Graph.RegularLift
open Finset Paper01.StarForest

set_option linter.unusedSectionVars false

variable {R C D : Type}

def baseCol (fixed : C) : C ⊕ D → C
  | .inl c => c
  | .inr _ => fixed

def lifted (G : Board R C) (fixed : C) : Board (R ⊕ D) (C ⊕ D)
  | .inl r, j => G r (baseCol fixed j)
  | .inr _, _ => true

/-- The unique physical address, or a public constant-one answer. -/
def address (fixed : C) : (R ⊕ D) × (C ⊕ D) → Option (R × C)
  | (.inl r, j) => some (r, baseCol fixed j)
  | (.inr _, _) => none

theorem cell_eq (G : Board R C) (fixed : C) (q : (R ⊕ D) × (C ⊕ D)) :
    lifted G fixed q.1 q.2 = ((address fixed q).map (Function.uncurry G)).getD true := by
  rcases q with ⟨r, j⟩
  cases r <;> rfl

/-- Extend the old matching by assigning each public row to its own copied column. -/
def extendMate (f : R → C) : R ⊕ D → C ⊕ D
  | .inl r => .inl (f r)
  | .inr z => .inr z

def decodeMate (fixed : C) (f : R ⊕ D → C ⊕ D) (r : R) : C :=
  baseCol fixed (f (.inl r))

theorem decode_legal {G : Board R C} {owner : C → R} (rep : Represents G owner)
    (fixed : C) {U : Finset (R ⊕ D)} {f : R ⊕ D → C ⊕ D}
    (legal : Legal (lifted G fixed) U f) :
    Legal G U.toLeft (decodeMate fixed f) := by
  have h : ∀ r ∈ U.toLeft, G r (decodeMate fixed f r) = true :=
    fun r hr => legal.1 (.inl r) (mem_toLeft.mp hr)
  refine ⟨h, ?_⟩
  intro r hr s hs he
  exact ((rep r _).1 (h r hr)).symm.trans
    ((congrArg owner he).trans ((rep s _).1 (h s hs)))

variable [Fintype D]

theorem extend_legal {G : Board R C} (fixed : C) {U : Finset R} {f : R → C}
    (legal : Legal G U f) :
    Legal (lifted (D := D) G fixed) (U.disjSum univ) (extendMate f) := by
  constructor
  · intro v hv
    cases v with
    | inl r => exact legal.1 r (inl_mem_disjSum.mp hv)
    | inr d => rfl
  · intro x hx y hy he
    cases x with
    | inl r =>
      cases y with
      | inl s =>
        exact congrArg Sum.inl (legal.2 (inl_mem_disjSum.mp hx)
          (inl_mem_disjSum.mp hy) (Sum.inl.inj he))
      | inr z => cases he
    | inr z =>
      cases y with
      | inl s => cases he
      | inr w => exact congrArg Sum.inr (Sum.inr.inj he)

/-- From every maximum matching of the lifted graph, delete public row edges
and merge the duplicate columns. Size drops by exactly the number of new rows. -/
theorem decode_maximum {G : Board R C} {owner : C → R} (rep : Represents G owner)
    (fixed : C) {U : Finset (R ⊕ D)} {f : R ⊕ D → C ⊕ D}
    (opt : Maximum (lifted G fixed) U f) :
    Maximum G U.toLeft (decodeMate fixed f) ∧
      U.card = U.toLeft.card + Fintype.card D := by
  have h := decode_legal rep fixed opt.1
  have addall := opt.2 _ _ (extend_legal (D := D) fixed h)
  simp only [card_disjSum, card_univ] at addall
  have decomp : U.toLeft.card + U.toRight.card = U.card := card_toLeft_add_card_toRight
  have bound := Finset.card_le_univ U.toRight
  have size : U.card = U.toLeft.card + Fintype.card D := by omega
  refine ⟨⟨h, ?_⟩, size⟩
  intro T g hg
  have other := opt.2 _ _ (extend_legal (D := D) fixed hg)
  simp only [card_disjSum, card_univ] at other
  omega

/-- Every old optimum extends to an optimum, so subtracting the public row
count decodes even when only the optimum size is returned. -/
theorem extend_maximum {G : Board R C} {owner : C → R} (rep : Represents G owner)
    (fixed : C) {U : Finset R} {f : R → C} (opt : Maximum G U f) :
    Maximum (lifted (D := D) G fixed) (U.disjSum univ) (extendMate f) ∧
      (U.disjSum (univ : Finset D)).card = U.card + Fintype.card D := by
  refine ⟨⟨extend_legal fixed opt.1, ?_⟩, by simp⟩
  intro T g hg
  have old := opt.2 _ _ (decode_legal rep fixed hg)
  have decomp : T.toLeft.card + T.toRight.card = T.card := card_toLeft_add_card_toRight
  have bound := Finset.card_le_univ T.toRight
  simp only [card_disjSum, card_univ]
  omega

section Promise
variable [Fintype R] [DecidableEq R] [Fintype C]

/-- This holds at every original and duplicate column. -/
theorem column_neighbors {G : Board R C} {owner : C → R} (rep : Represents G owner)
    (fixed : C) (j : C ⊕ D) :
    (univ.filter (fun r => lifted G fixed r j = true)) =
      ({owner (baseCol fixed j)} : Finset R).disjSum univ := by
  ext r
  cases r with
  | inl r =>
    simp only [mem_filter, mem_univ, true_and, inl_mem_disjSum, mem_singleton]
    change (G r (baseCol fixed j) = true) ↔ r = owner (baseCol fixed j)
    exact (rep r _).trans eq_comm
  | inr z =>
    simp only [mem_filter, mem_univ, true_and, inr_mem_disjSum, iff_true]
    rfl

theorem column_degree {G : Board R C} {owner : C → R} (rep : Represents G owner)
    (fixed : C) (j : C ⊕ D) :
    (univ.filter (fun r => lifted G fixed r j = true)).card = Fintype.card D + 1 := by
  rw [column_neighbors rep]
  simp [Nat.add_comm]

theorem active_rows {G : Board R C} {owner : C → R} (rep : Represents G owner)
    (fixed : C) :
    {r ∈ (univ : Finset (R ⊕ D)) | ∃ j : C ⊕ D, lifted G fixed r j = true} =
      (active owner).disjSum (univ : Finset D) := by
  classical
  ext r
  cases r with
  | inl r =>
    simp only [mem_filter, mem_univ, true_and, inl_mem_disjSum, active, mem_image]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨baseCol fixed j, (rep r _).1 hj⟩
    · rintro ⟨c, hc⟩
      exact ⟨.inl c, (rep r _).2 hc⟩
  | inr z =>
    simp only [mem_filter, mem_univ, true_and, inr_mem_disjSum, iff_true]
    exact ⟨.inl fixed, rfl⟩

end Promise

/-! Transcript simulation, charging repeated physical addresses separately. -/

def padReplies {A B : Type} (key : A → Option B) : List A → List Bool → List Bool
  | [], _ => []
  | q :: qs, bits =>
    match key q with
    | none => true :: padReplies key qs bits
    | some _ => bits.headD false :: padReplies key qs bits.tail

theorem pad_correct {A B : Type} (key : A → Option B) (read : B → Bool) (batch : List A) :
    padReplies key batch ((batch.filterMap key).map read) =
      batch.map (fun q => ((key q).map read).getD true) := by
  induction batch with
  | nil => rfl
  | cons q qs ih =>
    cases h : key q <;> simp [padReplies, List.filterMap, h, ih]

structure Rule (A S : Type) where
  ask : S → List A
  update : S → List Bool → S

/-- State can retain the whole history and private tape. Both actions depend
only on that state and on the just-received answers. -/
def pull {A B S : Type} (key : A → Option B) (rule : Rule A S) : Rule B S :=
  ⟨fun st => (rule.ask st).filterMap key,
    fun st bits => rule.update st (padReplies key (rule.ask st) bits)⟩

def run {A S : Type} (rule : Rule A S) (read : A → Bool) :
    ℕ → S → S × ℕ
  | 0, st => (st, 0)
  | t+1, st =>
    let qs := rule.ask st
    let next := rule.update st (qs.map read)
    let out := run rule read t next
    (out.1, qs.length + out.2)

theorem simulate {A B S : Type} (key : A → Option B) (rule : Rule A S)
    (read : B → Bool) (t : ℕ) (st : S) :
    let old := run (pull key rule) read t st
    let virt := run rule (fun q => ((key q).map read).getD true) t st
    old.1 = virt.1 ∧ old.2 ≤ virt.2 := by
  induction t generalizing st with
  | zero => exact ⟨rfl, le_rfl⟩
  | succ t ih =>
    simp only [run, pull, pad_correct]
    have h := ih (rule.update st ((rule.ask st).map fun q => ((key q).map read).getD true))
    exact ⟨h.1, Nat.add_le_add (List.length_filterMap_le ..) h.2⟩

omit [Fintype D] in
theorem simulate_lift {S : Type} (G : Board R C) (fixed : C)
    (rule : Rule ((R ⊕ D) × (C ⊕ D)) S) (t : ℕ) (st : S) :
    let old := run (pull (address fixed) rule) (Function.uncurry G) t st
    let virt := run rule (Function.uncurry (lifted G fixed)) t st
    old.1 = virt.1 ∧ old.2 ≤ virt.2 := by
  have eqRead : Function.uncurry (lifted (D := D) G fixed) =
      fun q => (((address fixed q).map (Function.uncurry G)).getD true) := by
    funext q
    exact cell_eq G fixed q
  rw [eqRead]
  exact simulate .. 

/-- A chronological trace of physical addresses; batch boundaries are still
fixed by the same rule and round count as in `run`. -/
def trace {A S : Type} (rule : Rule A S) (read : A → Bool) : ℕ → S → List A
  | 0, _ => []
  | t+1, st =>
    let qs := rule.ask st
    qs ++ trace rule read t (rule.update st (qs.map read))

theorem trace_pull {A B S : Type} (key : A → Option B) (rule : Rule A S)
    (read : B → Bool) (t : ℕ) (st : S) :
    trace (pull key rule) read t st =
      (trace rule (fun q => ((key q).map read).getD true) t st).filterMap key := by
  induction t generalizing st with
  | zero => rfl
  | succ t ih =>
    simp only [trace, pull, pad_correct, List.filterMap_append]
    exact congrArg ((rule.ask st).filterMap key ++ ·) (ih _)

/-- If repeated addresses are cached across batches, the pathwise number of
distinct physical reads is also bounded by the virtual path's first reads. -/
theorem distinct_filterMap_le {A B : Type} [DecidableEq A] [DecidableEq B]
    (key : A → Option B) (qs : List A) :
    (qs.filterMap key).toFinset.card ≤ qs.toFinset.card := by
  have sub : (qs.filterMap key).toFinset.image (some : B → Option B) ⊆ qs.toFinset.image key := by
    rintro v hv
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨a, ha, He⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hb)
    exact Finset.mem_image.mpr ⟨a, List.mem_toFinset.mpr ha, He⟩
  calc (qs.filterMap key).toFinset.card =
      ((qs.filterMap key).toFinset.image (some : B → Option B)).card :=
        (Finset.card_image_of_injective _ (Option.some_injective B)).symm
    _ ≤ (qs.toFinset.image key).card := Finset.card_le_card sub
    _ ≤ qs.toFinset.card := Finset.card_image_le

theorem simulate_lift_first_reads {S : Type} [DecidableEq R] [DecidableEq C] [DecidableEq D]
    (G : Board R C) (fixed : C) (rule : Rule ((R ⊕ D) × (C ⊕ D)) S) (t : ℕ) (st : S) :
    (trace (pull (address fixed) rule) (Function.uncurry G) t st).toFinset.card ≤
      (trace rule (Function.uncurry (lifted G fixed)) t st).toFinset.card := by
  have eqRead : Function.uncurry (lifted (D := D) G fixed) =
      fun q => (((address fixed q).map (Function.uncurry G)).getD true) := by
    funext q
    exact cell_eq G fixed q
  rw [eqRead, trace_pull]
  apply distinct_filterMap_le

#print axioms simulate_lift_first_reads
#print axioms decode_maximum
#print axioms extend_maximum
#print axioms column_degree
#print axioms active_rows
#print axioms simulate_lift

end Paper01.Graph.RegularLift





