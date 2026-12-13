import NearRiskTrace

/-!
The same two possible row ranks cover disagreements with *either* game.
A zero-based even batch can provisionally pay one new row. For a fixed
column rank, the true boards together pay at most one row, including the
terminal column. This is a pointwise statement on full permutations.
-/
namespace Paper01.PaperSix
open Finset NearSimulation NearBoards
open scoped Classical
noncomputable section
variable {n : ℕ}

def miss (r : ℕ) (sizes : ℕ → ℕ) (m : ℕ) (w : World n) (q : Cell n) : Prop :=
  ∃ bit : Bool, sim r sizes w m q ≠ real r sizes bit w q

private def provisional (n m : ℕ) : Finset (Fin n) :=
  univ.filter fun i => m = 2 * i.val

private def paying (n r : ℕ) (sizes : ℕ → ℕ) (m ci : ℕ) : Finset (Fin n) :=
  univ.filter fun i => (m+1)/2 ≤ i.val ∧ i.val < r ∧
    ci < sizes i.val ∧ (sizes (i.val+1) ≤ ci ∨ i.val+1 = r)

def ranks (n r : ℕ) (sizes : ℕ → ℕ) (m ci : ℕ) : Finset (Fin n) :=
  provisional n m ∪ paying n r sizes m ci

theorem ranks_free {i : Fin n} {r : ℕ} {sizes : ℕ → ℕ} {m ci : ℕ}
    (hi : i ∈ ranks n r sizes m ci) : (m+1)/2 ≤ i.val := by
  rcases mem_union.mp hi with hp | hp
  · have he : m = 2 * i.val := (mem_filter.mp hp).2
    omega
  · exact (mem_filter.mp hp).2.1

private theorem paying_unique (n r : ℕ) (sizes : ℕ → ℕ) (m ci : ℕ)
    (h : Thresholds n r sizes) : (paying n r sizes m ci).card ≤ 1 := by
  have cannot (i j : Fin n) (hi : i ∈ paying n r sizes m ci)
      (hj : j ∈ paying n r sizes m ci) (lt : i.val < j.val) : False := by
    obtain ⟨_,_,_,hl⟩ := (mem_filter.mp hi).2
    obtain ⟨_,jr,hu,_⟩ := (mem_filter.mp hj).2
    have le := h.mono (a := i.val+1) (b := j.val) lt jr.le
    omega
  apply card_le_one.mpr
  intro i hi j hj
  apply Fin.ext
  exact le_antisymm (le_of_not_gt (cannot j i hj hi)) (le_of_not_gt (cannot i j hi hj))

theorem ranks_card (n r : ℕ) (sizes : ℕ → ℕ) (m ci : ℕ) (h : Thresholds n r sizes) :
    (ranks n r sizes m ci).card ≤ 2 := by
  have one : (provisional n m).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have ei : m = 2 * i.val := (mem_filter.mp hi).2
    have ej : m = 2 * j.val := (mem_filter.mp hj).2
    omega
  exact (card_union_le _ _).trans (Nat.add_le_add one (paying_unique n r sizes m ci h))

/-- In a zero-based odd batch there is no provisional row. -/
theorem ranks_card_odd (n r : ℕ) (sizes : ℕ → ℕ) (m ci : ℕ) (h : Thresholds n r sizes)
    (ho : m % 2 = 1) : (ranks n r sizes m ci).card ≤ 1 := by
  have none : provisional n m = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have ei : m = 2 * i.val := (mem_filter.mp hi).2
    omega
  rw [ranks, none, empty_union]
  exact paying_unique n r sizes m ci h

theorem miss_mem {r : ℕ} {sizes : ℕ → ℕ} {m : ℕ}
    (w : World n) (q : Cell n) (h : Thresholds n r sizes) (hm : m < 2*r-1)
    (hx : miss r sizes m w q) :
    w.1.symm q.1 ∈ ranks n r sizes m (w.2.symm q.2).val ∧
      (w.2.symm q.2).val < sizes (m/2+1) := by
  obtain ⟨bit,hne⟩ := hx
  have coarse : NearOracle.region r sizes w.1 w.2 m q := by
    by_contra safe
    exact hne (NearOracle.eq_of_safe r sizes w.1 w.2 bit m hm
      (fun _ _ ab br => h.mono ab br) q safe)
  let i := (w.1.symm q.1).val
  let j := (w.2.symm q.2).val
  change (m+1)/2 ≤ i ∧ i < r ∧ j < sizes (m/2+1) at coarse
  refine ⟨mem_union.mpr ?_,coarse.2.2⟩
  by_cases now : m = 2*i
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _,now⟩)
  refine Or.inr (mem_filter.mpr ⟨mem_univ _,coarse.1,coarse.2.1,?_⟩)
  have later : ¬ 2*i ≤ m := by omega
  unfold real at hne
  rw [board_eq] at hne
  change (if i < r ∧ 2*i ≤ m ∧ j < sizes i ∧ (m = 2*i ∨ sizes (i+1) ≤ j)
    then (1 : ℚ) else 0) ≠
      (if (i < r ∧ sizes (i+1) ≤ j ∧ j < sizes i) ∨ (bit = true ∧ i+1 = r ∧ j < sizes r)
        then 1 else 0) at hne
  rw [if_neg (fun hp => later hp.2.1)] at hne
  split at hne
  · rename_i paid
    rcases paid with ⟨_,lo,hi⟩ | ⟨_,last,hi⟩
    · exact ⟨hi,Or.inl lo⟩
    · exact ⟨hi.trans_le (h.mono coarse.2.1.le le_rfl),Or.inr last⟩
  · exact (hne rfl).elim

#print axioms ranks_card
#print axioms ranks_card_odd
#print axioms miss_mem
end
end Paper01.PaperSix
