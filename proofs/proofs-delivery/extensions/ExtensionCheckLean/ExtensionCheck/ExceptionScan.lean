import ExtensionCheck.ExceptionUpper
import ExtensionCheck.BalancedBatches
import ExtensionCheck.ObservedMatching

/-! A stopped scan in the original Boolean adjacency table. In its first
batch it also reads the fixed reserve set. Every column submitted is read
in full, and subsequent batches depend only on earlier degree tests. -/
namespace Paper01.Graph.ExceptionScan
open Finset HiddenSearch ExceptionUpper ObservedMatching DegreeException

variable {h n : ℕ} [NeZero h]
set_option linter.unusedSectionVars false

/-- The first argument to each recursive call is the current reserve, empty
after the first batch. A full column is recognized within the submitted group. -/
def submitted (candidate : Fin h → Fin n) (mark : Fin h → Bool) (w : Fin h) :
    Finset (Fin n) → List (Finset (Fin h)) → List (Finset (Fin n))
  | _, [] => []
  | reserve, q :: qs =>
    (reserve ∪ q.image (fun i => candidate (label w i))) ::
    if ∃ i ∈ q, mark (label w i) = true then [] else submitted candidate mark w ∅ qs

theorem num_batches (candidate : Fin h → Fin n) (mark : Fin h → Bool) (w : Fin h)
    (reserve : Finset (Fin n)) (qs : List (Finset (Fin h))) :
    (submitted candidate mark w reserve qs).length ≤ qs.length := by
  induction qs generalizing reserve with
  | nil => simp [submitted]
  | cons q qs ih =>
    by_cases H : ∃ i ∈ q, mark (label w i) = true <;> simp [submitted, H, ih]

theorem total_columns (candidate : Fin h → Fin n) (mark : Fin h → Bool) (w : Fin h)
    (reserve : Finset (Fin n)) (qs : List (Finset (Fin h))) :
    volume (submitted candidate mark w reserve qs) ≤ reserve.card + volume (visited mark w qs) := by
  induction qs generalizing reserve with
  | nil => simp [submitted, visited, volume]
  | cons q qs ih =>
    have H := (card_union_le reserve (q.image (fun i => candidate (label w i)))).trans
      (Nat.add_le_add_left card_image_le _)
    by_cases hit : ∃ i ∈ q, mark (label w i) = true
    · simpa [submitted, visited, hit, volume] using H
    · have hb := ih (∅ : Finset (Fin n))
      simp only [card_empty, Nat.zero_add] at hb
      simp only [submitted, visited, if_neg hit, volume]
      omega

theorem reserve_read (candidate : Fin h → Fin n) (mark : Fin h → Bool) (w : Fin h)
    (reserve : Finset (Fin n)) {qs : List (Finset (Fin h))} (hne : qs ≠ []) :
    reserve ⊆ covered (submitted candidate mark w reserve qs) := by
  cases qs with
  | nil => contradiction
  | cons q qs => exact (subset_union_left : reserve ⊆ _).trans subset_union_left

theorem column_read (candidate : Fin h → Fin n) (mark : Fin h → Bool) (w : Fin h)
    (reserve : Finset (Fin n)) (qs : List (Finset (Fin h))) (i : Fin h)
    (hi : i ∈ covered (visited mark w qs)) :
    candidate (label w i) ∈ covered (submitted candidate mark w reserve qs) := by
  induction qs generalizing reserve with
  | nil => simp [visited, covered] at hi
  | cons q qs ih =>
    by_cases hq : i ∈ q
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i,hq,rfl⟩))
    · by_cases hit : ∃ t ∈ q, mark (label w t) = true
      · simp [visited, hit, covered, hq] at hi
      · simp only [visited, if_neg hit, covered, mem_union, hq, false_or] at hi
        simp only [submitted, if_neg hit, covered]
        exact mem_union_right _ (ih ∅ hi)

/-- Certified finite upper bound. The schedule is fixed before the board.
The sums are over a uniform private cyclic shift. Costs count all submitted
cells, including repetitions across batches. -/
theorem working_upper {d b : ℕ} (hb : 0 < b)
    (candidate : Fin h → Fin n) (reserve : Finset (Fin n)) (hr : reserve.card = d+1) :
    ∃ qs : List (Finset (Fin h)), qs.length = b ∧
    ∀ board : Fin n → Fin n → Bool,
      (∀ c, d ≤ (columnNeighbors board c).card) →
      (∃ t, d+1 ≤ (columnNeighbors board (candidate t)).card) →
      (univ.biUnion (columnNeighbors board)).card ≤ d+1 →
      let mark := fun t => decide (d+1 ≤ (columnNeighbors board (candidate t)).card)
      let B := fun w => submitted candidate mark w reserve qs
      (∀ w, (B w).length ≤ b ∧
        ∃ x, decodeBits (covered (B w)) (fun c i => board i c.val) d = some x ∧
          Valid (columnNeighbors board) x ∧
          ∀ k, HasMatching (columnNeighbors board) k → k ≤ d+1) ∧
      (∑ w : Fin h, ((n * volume (B w) : ℕ) : ℝ))/h ≤
        n*((d+1:ℕ) + ((h:ℝ)*(b+1)/(2*b)+1/2)) := by
  obtain ⟨qs, hf, hall, hv, hlen, hmax⟩ := BalancedBatches.exists_balanced (h:=h) hb
  refine ⟨qs, hlen, ?_⟩
  intro board hd ht hact
  obtain ⟨target, ht⟩ := ht
  let mark (t : Fin h) := decide (d+1 ≤ (columnNeighbors board (candidate t)).card)
  let B (w : Fin h) := submitted candidate mark w reserve qs
  have htarget : mark target = true := by simpa [mark] using ht
  have hn : qs ≠ [] := by intro he; simp [he] at hlen; omega
  change (∀ w, (B w).length ≤ b ∧ _) ∧ _
  constructor
  · intro w
    refine ⟨(num_batches candidate mark w reserve qs).trans hlen.le, ?_⟩
    have hr' := card_le_card (reserve_read candidate mark w reserve hn)
    rw [hr] at hr'
    have hpos : position target w ∈ covered qs := by rw [hall]; exact mem_univ _
    obtain ⟨i, hi, hai⟩ := found (w:=w) (by simpa using htarget) qs hpos
    have hcol := column_read candidate mark w reserve qs i hi
    have hfull : ∃ c : ↥(covered (B w)), d+1 ≤ (columnNeighbors board c.val).card := by
      exact ⟨⟨_,hcol⟩, by simpa [mark] using hai⟩
    exact decode_read_columns _ (columnNeighbors board) d hr' (fun c => hd c.val) hfull hact
  · have havg := finite_search_bound qs hb hf hv hmax mark target htarget
    have hpos : (0:ℝ)<h := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h)
    have hc (w : Fin h) :
        (n * volume (B w) : ℕ) ≤ n*(reserve.card + volume (visited mark w qs)) :=
      Nat.mul_le_mul_left n (total_columns candidate mark w reserve qs)
    have hsum : (∑ w : Fin h, ((n * volume (B w) : ℕ) : ℝ)) ≤
        ∑ w : Fin h, (n:ℝ)*(reserve.card + (volume (visited mark w qs) : ℝ)) := by
      apply sum_le_sum
      intro w _
      exact_mod_cast hc w
    have H := div_le_div_of_nonneg_right hsum hpos.le
    simp only [mul_add, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_sum, hr, Nat.cast_add, Nat.cast_one] at H
    have D := mul_le_mul_of_nonneg_left havg (show 0 ≤ (n:ℝ) by positivity)
    change (∑ w : Fin h, ((n * volume (B w) : ℕ) : ℝ))/h ≤
      (n:ℝ)*((((d+1:ℕ):ℝ)) + ((h:ℝ)*(b+1)/(2*b)+1/2))
    simp only [Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ _ := H
      _ = (n:ℝ)*((d+1) + (∑ w : Fin h, (volume (visited mark w qs) : ℝ))/h) := by field_simp
      _ ≤ (n:ℝ)*((d+1) + ((h:ℝ)*(b+1)/(2*b)+1/2)) := by nlinarith only [D]

#print axioms working_upper
end Paper01.Graph.ExceptionScan


