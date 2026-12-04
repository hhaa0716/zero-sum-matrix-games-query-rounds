import GroupedTrial
import GroupedRowDraw
import DensePrefix

/-! The prefix state used by the grouped algorithm in §5. Each update writes
the physical row subsets obtained before the current center is selected, then
the three draw lists from the local round. Mark tallies and older answers
are invariant under these writes. -/
namespace Paper01.Upper.GroupedPrefix

open Finset DenseStage
open scoped Classical
noncomputable section

structure State (n N k : ℕ) where
  tape : Tape n N k
  draws : ℕ → ℕ → Finset (Fin n)

abbrev Code (n H : ℕ) := Fin H → Finset (Fin n)
abbrev Atom (n N k H : ℕ) := Code n H × DensePrefix.Atom n N k

variable {n N k H : ℕ}

def extend (c : Code n H) (h : ℕ) : Finset (Fin n) :=
  if hh : h < H then c ⟨h,hh⟩ else ∅

@[simp] theorem extend_fin (c : Code n H) (h : Fin H) : extend c h.val = c h := by
  simp [extend,h.isLt]

def update (t : ℕ) (st : State n N k) (a : Atom n N k H) : State n N k where
  tape := DensePrefix.write t st.tape a.2
  draws j h := if j = t then extend a.1 h else st.draws j h

def groups (A : Matrix n) (st : State n N k) (T : ℕ) (v δ : ℝ) (L t h : ℕ) :
    Finset (Fin n) :=
  GroupMarks.group (GroupedTrial.marks (GroupedTrial.data A st.tape st.draws T v δ L) v δ) t h

def selected (st : State n N k) (t : ℕ) (c : Code n H) : Set (Fin n) :=
  {i | (∃ j < t, ∃ h, i ∈ st.draws j h) ∨ (∃ j < t, ∃ r, st.tape.dualRows j r = i) ∨
         ∃ h : Fin H, i ∈ c h}

theorem rows_before (st : State n N k) (T t : ℕ) (a : Atom n N k H) {j : ℕ} (hj : j < t) :
    GroupedTrial.rows (update t st a).tape (update t st a).draws T j =
      GroupedTrial.rows st.tape st.draws T j := by
  ext i
  change ((∃ u ≤ j, u < T ∧ ∃ h, i ∈ (update t st a).draws u h) ∨
          (∃ u < j, ∃ r, (update t st a).tape.dualRows u r = i)) ↔ _
  constructor <;> rintro (⟨u,hu,ht,h,hi⟩ | ⟨u,hu,r,hr⟩)
  · exact Or.inl ⟨u,hu,ht,h,by simpa [update, (lt_of_le_of_lt hu hj).ne] using hi⟩
  · exact Or.inr ⟨u,hu,r,by simpa [update,DensePrefix.write,(hu.trans hj).ne] using hr⟩
  · exact Or.inl ⟨u,hu,ht,h,by simpa [update, (lt_of_le_of_lt hu hj).ne] using hi⟩
  · exact Or.inr ⟨u,hu,r,by simpa [update,DensePrefix.write,(hu.trans hj).ne] using hr⟩

theorem rows_now (st : State n N k) (T t : ℕ) (ht : t < T) (a : Atom n N k H) :
    GroupedTrial.rows (update t st a).tape (update t st a).draws T t = selected st t a.1 := by
  ext i
  constructor
  · rintro (⟨u,hu,_,h,hi⟩ | ⟨u,hu,r,hr⟩)
    · rcases hu.lt_or_eq with hlt | rfl
      · exact Or.inl ⟨u,hlt,h,by simpa [update,hlt.ne] using hi⟩
      · by_cases hh : h < H
        · exact Or.inr (Or.inr ⟨⟨h,hh⟩,by simpa [update,extend,hh] using hi⟩)
        · simp [update,extend,hh] at hi
    · exact Or.inr (Or.inl ⟨u,hu,r,by simpa [update,DensePrefix.write,hu.ne] using hr⟩)
  · rintro (⟨u,hu,h,hi⟩ | ⟨u,hu,r,hr⟩ | ⟨h,hi⟩)
    · exact Or.inl ⟨u,hu.le,hu.trans ht,h,by simpa [update,hu.ne] using hi⟩
    · exact Or.inr ⟨u,hu,r,by simpa [update,DensePrefix.write,hu.ne] using hr⟩
    · exact Or.inl ⟨t,le_rfl,ht,h.val,by simpa [update] using hi⟩

theorem data_before (A : Matrix n) (st : State n N k) (T : ℕ) (v δ : ℝ)
    (L t : ℕ) (a : Atom n N k H) {j : ℕ} (hj : j < t) :
    GroupedTrial.data A (update t st a).tape (update t st a).draws T v δ L j =
      GroupedTrial.data A st.tape st.draws T v δ L j := by
  simp only [GroupedTrial.data, rows_before st T t a hj]
  exact DensePrefix.localData_write_ne A _ st.tape v δ L t a.2 hj.ne

theorem tally_before (M M' : ℕ → Finset (Fin n)) (j : ℕ) (h : ∀ u < j, M u = M' u)
    (i : Fin n) : GroupMarks.tally M j i = GroupMarks.tally M' j i := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [GroupMarks.tally, ih (fun u hu => h u (Nat.lt_succ_of_lt hu)), h j (Nat.lt_succ_self _)]

theorem groups_before (A : Matrix n) (st : State n N k) (T : ℕ) (v δ : ℝ)
    (L t : ℕ) (a : Atom n N k H) {j : ℕ} (hj : j ≤ t) (h : ℕ) :
    groups A (update t st a) T v δ L j h = groups A st T v δ L j h := by
  unfold groups GroupMarks.group
  apply filter_congr
  intro i _
  rw [tally_before _ (GroupedTrial.marks (GroupedTrial.data A st.tape st.draws T v δ L) v δ) j
    (fun u hu => by simp only [GroupedTrial.marks,data_before A st T v δ L t a (lt_of_lt_of_le hu hj)]) i]

def validPrefix (A : Matrix n) (st : State n N k) (T H : ℕ) (v δ η : ℝ) (L m j : ℕ) : Prop :=
  ∀ u < j,
    (∀ h : Fin H, GroupedRowDraw.Covers A (groups A st T v δ L u h) (st.draws u h) v δ η) ∧
    ((RestrictedSolve.feasible A (GroupedTrial.rows st.tape st.draws T u) v).Nonempty →
      SampleGood A (GroupedTrial.rows st.tape st.draws T u) st.tape v δ L m u)

theorem validPrefix_zero (A : Matrix n) (st : State n N k) (T H : ℕ) (v δ η : ℝ)
    (L m : ℕ) : validPrefix A st T H v δ η L m 0 := by
  intro t ht
  omega

theorem validPrefix_update (A : Matrix n) (st : State n N k) (T H : ℕ)
    (v δ η : ℝ) (L m t : ℕ) (ht : t < T) (a : Atom n N k H)
    (prev : validPrefix A st T H v δ η L m t)
    (cover : ∀ h : Fin H, GroupedRowDraw.Covers A (groups A st T v δ L t h) (a.1 h) v δ η)
    (fresh : (RestrictedSolve.feasible A (selected st t a.1) v).Nonempty →
      SampleGood A (selected st t a.1) (DensePrefix.write t st.tape a.2) v δ L m t) :
    validPrefix A (update t st a) T H v δ η L m (t+1) := by
  intro u hu
  rcases (Nat.le_of_lt_succ hu).lt_or_eq with hlt | rfl
  · obtain ⟨cov, hg⟩ := prev u hlt
    constructor
    · intro h
      rw [groups_before A st T v δ L t a hlt.le h]
      simpa only [update,if_neg hlt.ne] using cov h
    · rw [rows_before st T t a hlt]
      intro hf
      exact (DensePrefix.sampleGood_write_ne A _ st.tape v δ L m t a.2 hlt.ne).mpr (hg hf)
  · constructor
    · intro h
      rw [groups_before A st T v δ L _ a le_rfl h]
      simpa [update] using cover h
    · rw [rows_now st T _ ht a]
      exact fresh

#print axioms groups_before
#print axioms validPrefix_update

end
end Paper01.Upper.GroupedPrefix
