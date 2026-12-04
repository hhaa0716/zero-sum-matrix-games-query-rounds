import Endpoint14.CausalCompiler
import Mathlib.Data.Finset.Card

/-! A causal plan may revisit cells both in a single batch and at later
stages. Removing all such repetitions preserves the observable information
in every prefix and allows exactly the same final answer. -/
namespace Paper01.Upper.CachedCompiler
open Paper01.Adaptive Paper01.Upper.CausalCompiler Finset

variable {Cell Entry Result : Type} [DecidableEq Cell]

abbrev Plan (Cell Entry : Type) := Board Cell Entry → ℕ → List Cell

/-- Cells observed during the first t batches. -/
def seen (plan : Plan Cell Entry) (A : Board Cell Entry) : ℕ → Finset Cell
  | 0 => ∅
  | t+1 => seen plan A t ∪ (plan A t).toFinset

noncomputable def cached (plan : Plan Cell Entry) (A : Board Cell Entry) (t : ℕ) : List Cell :=
  ((plan A t).toFinset \ seen plan A t).toList

theorem mem_seen (plan : Plan Cell Entry) (A : Board Cell Entry) (t : ℕ) (p : Cell) :
    p ∈ seen plan A t ↔ ∃ j < t, p ∈ plan A j := by
  induction t with
  | zero => simp [seen]
  | succ t ih =>
    simp only [seen, mem_union, ih, List.mem_toFinset]
    constructor
    · rintro (⟨j,hj,hp⟩ | hp)
      · exact ⟨j, by omega, hp⟩
      · exact ⟨t, by omega, hp⟩
    · rintro ⟨j,hj,hp⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · exact Or.inl ⟨j,h,hp⟩
      · exact Or.inr hp

theorem agree_iff (plan : Plan Cell Entry) (A B : Board Cell Entry) (t : ℕ) :
    agree plan A B t ↔ ∀ p ∈ seen plan A t, A p = B p := by
  constructor
  · intro h p hp
    obtain ⟨j,hj,hp⟩ := (mem_seen ..).1 hp
    exact h j hj p hp
  · intro h j hj p hp
    exact h p ((mem_seen ..).2 ⟨j,hj,hp⟩)

theorem cached_seen (plan : Plan Cell Entry) (A : Board Cell Entry) (t : ℕ) :
    seen (cached plan) A t = seen plan A t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [seen, ih, cached, toList_toFinset]
    ext p
    simp only [mem_union, mem_sdiff]
    tauto

theorem cached_agree (plan : Plan Cell Entry) (A B : Board Cell Entry) (t : ℕ) :
    agree (cached plan) A B t ↔ agree plan A B t := by
  simp only [agree_iff, cached_seen]

theorem cached_causal {ok : Board Cell Entry → Prop} {plan : Plan Cell Entry}
    {answer : Board Cell Entry → Result} {T : ℕ} (caus : Causal ok plan answer T) :
    Causal ok (cached plan) answer T := by
  constructor
  · intro A B ha hb t ht agreeCached
    have past := (cached_agree ..).1 agreeCached
    have old (j : ℕ) (hj : j < t) : plan A j = plan B j :=
      caus.next A B ha hb j (by omega) (fun l hl p hp => past l (by omega) p hp)
    have es : seen plan A t = seen plan B t := by
      ext p
      simp only [mem_seen]
      constructor
      · rintro ⟨j,hj,hp⟩
        exact ⟨j,hj,old j hj ▸ hp⟩
      · rintro ⟨j,hj,hp⟩
        exact ⟨j,hj,(old j hj).symm ▸ hp⟩
    simp only [cached, es, caus.next A B ha hb t ht past]
  · intro A B ha hb h
    exact caus.final A B ha hb ((cached_agree ..).1 h)

theorem cached_count (plan : Plan Cell Entry) (A : Board Cell Entry) (T : ℕ) :
    (∑ t ∈ range T, (cached plan A t).length) = (seen plan A T).card := by
  induction T with
  | zero => simp [seen]
  | succ T ih =>
    rw [sum_range_succ, ih]
    let S := seen plan A T
    let Q := (plan A T).toFinset
    change S.card + (Q \ S).toList.length = (S ∪ Q).card
    rw [length_toList]
    have eq : S ∪ (Q \ S) = S ∪ Q := by ext; simp
    rw [← eq, card_union_of_disjoint disjoint_sdiff_self_right]

theorem cached_batch_le (plan : Plan Cell Entry) (A : Board Cell Entry) (t : ℕ) :
    (cached plan A t).length ≤ (plan A t).length := by
  rw [cached, length_toList]
  exact (card_le_card sdiff_subset).trans (List.toFinset_card_le _)

/-- The cached history-only rule returns the original answer and reads each
physical cell at most once. Cost is simultaneously bounded by the board
size and by the cost of the initial plan. -/
theorem compile [Fintype Cell] {ok : Board Cell Entry → Prop} {plan : Plan Cell Entry}
    {answer : Board Cell Entry → Result} {T : ℕ} (caus : Causal ok plan answer T)
    (fallback : Result) :
    ∃ (rule : Rule Cell Entry) (out : Transcript Cell Entry → Result),
      ∀ A, ok A → out (run rule (fun _ => A) T) = answer A ∧
        queryCount (run rule (fun _ => A) T) ≤
          min (Fintype.card Cell) (∑ t ∈ range T, (plan A t).length) := by
  let hp := cached_causal caus
  refine ⟨queryRule ok (cached plan), readOutput fallback ok (cached plan) answer T, ?_⟩
  intro A ha
  refine ⟨compiled_output hp A ha fallback, ?_⟩
  rw [compiled_cost hp A ha]
  apply le_min
  · rw [cached_count]
    exact card_le_univ _
  · exact sum_le_sum (fun t _ => cached_batch_le plan A t)

#print axioms cached_causal
#print axioms compile
end Paper01.Upper.CachedCompiler
