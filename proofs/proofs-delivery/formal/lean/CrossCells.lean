import CrossHistory
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Resource accounting for a concrete sequence of expanding subgames and
support-line scans. Only the rectangles that were actually queried enter
the union, so an overflow reported by the last scan incurs no rectangle cost. -/
namespace BinaryReduction.CrossCells

open Finset

abbrev Actions (n : ℕ) := ℕ → Finset (Fin n)

variable {n : ℕ}

def rectangles (R C : Actions n) (P : ℕ) : Finset (Fin n × Fin n) :=
  (range P).biUnion (fun t => R t ×ˢ C t)

def cross (X Y : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (X ×ˢ univ) ∪ (univ ×ˢ Y)

def lines (X Y : Actions n) (P : ℕ) : Finset (Fin n × Fin n) :=
  (range P).biUnion (fun t => cross (X t) (Y t))

def requested (R C X Y : Actions n) (P : ℕ) : Finset (Fin n × Fin n) :=
  rectangles R C P ∪ lines X Y P

private theorem growth (R : Actions n) {m b P : ℕ} (h0 : (R 0).card ≤ m)
    (hadd : ∀ t, t+1<P → (R (t+1) \ R t).card ≤ b) (t : ℕ) (ht : t<P) :
    (R t).card ≤ m + t*b := by
  induction t with
  | zero => simpa using h0
  | succ t ih =>
    have he : R (t+1) ⊆ R t ∪ (R (t+1) \ R t) := by
      intro i hi
      by_cases hr : i ∈ R t
      · exact mem_union_left _ hr
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hi,hr⟩)
    calc
      _ ≤ (R t ∪ (R (t+1) \ R t)).card := card_le_card he
      _ ≤ (R t).card + (R (t+1) \ R t).card := card_union_le ..
      _ ≤ (m+t*b)+b := Nat.add_le_add (ih (by omega)) (hadd t ht)
      _ = _ := by ring

private theorem nested_subset (R : Actions n) {P : ℕ}
    (nested : ∀ t, t+1<P → R t ⊆ R (t+1)) {i j : ℕ}
    (hij : i ≤ j) (hj : j<P) : R i ⊆ R j := by
  induction j with
  | zero =>
    rw [Nat.eq_zero_of_le_zero hij]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | h
    · rfl
    · exact (ih (by omega) (by omega)).trans (nested j hj)

/-- A path may stop after any P ≤ T scans. Nesting and the incremental cap
are assumed only between two successive *read* rectangles. In particular
neither is required of the new violating sets reported by scan P. -/
theorem cached_path (R C X Y : Actions n) (m b k P T : ℕ) (hp : P ≤ T)
    (seed : (R 0).card ≤ m ∧ (C 0).card ≤ m)
    (nested : ∀ t, t+1<P → R t ⊆ R (t+1) ∧ C t ⊆ C (t+1))
    (added : ∀ t, t+1<P →
      (R (t+1) \ R t).card ≤ b ∧ (C (t+1) \ C t).card ≤ b)
    (supports : ∀ t, t<P → (X t).card ≤ k ∧ (Y t).card ≤ k) :
    (requested R C X Y P).card ≤ min (n^2) ((m + T*b)^2 + 2*n*k*T) := by
  apply le_min
  · simpa [pow_two] using card_le_univ (requested R C X Y P)
  have hrect : (rectangles R C P).card ≤ (m+T*b)^2 := by
    cases P with
    | zero => simp [rectangles]
    | succ p =>
      have same : rectangles R C (p+1) ⊆ R p ×ˢ C p := by
        intro ij hij
        obtain ⟨t,ht,hij⟩ := mem_biUnion.mp hij
        have htp : t ≤ p := Nat.le_of_lt_succ (mem_range.mp ht)
        exact mem_product.mpr ⟨nested_subset R (fun t h => (nested t h).1) htp (by omega)
          (mem_product.mp hij).1, nested_subset C (fun t h => (nested t h).2) htp (by omega)
          (mem_product.mp hij).2⟩
      have hpt := Nat.add_le_add_left (Nat.mul_le_mul_right b (show p ≤ T by omega)) m
      have hr := (growth R seed.1 (fun t h => (added t h).1) p (by omega)).trans hpt
      have hc := (growth C seed.2 (fun t h => (added t h).2) p (by omega)).trans hpt
      exact (card_le_card same).trans (by simpa [pow_two] using Nat.mul_le_mul hr hc)
  have hl : (lines X Y P).card ≤ P*(2*n*k) := by
    apply (card_biUnion_le_card_mul (range P) (fun t => cross (X t) (Y t)) (2*n*k) ?_).trans
    · simp
    intro t ht
    obtain ⟨hx,hy⟩ := supports t (mem_range.mp ht)
    have h := card_union_le (X t ×ˢ (univ : Finset (Fin n))) ((univ : Finset (Fin n)) ×ˢ Y t)
    simp only [card_product, card_univ, Fintype.card_fin] at h
    calc
      _ ≤ (X t).card*n + n*(Y t).card := h
      _ ≤ k*n+n*k := Nat.add_le_add (Nat.mul_le_mul_right _ hx) (Nat.mul_le_mul_left _ hy)
      _ = _ := by ring
  apply (card_union_le (rectangles R C P) (lines X Y P)).trans
  exact Nat.add_le_add hrect (by
    simpa [Nat.mul_comm P, Nat.mul_comm T] using hl.trans (Nat.mul_le_mul_right _ hp))

#print axioms cached_path

open BinaryReduction.CrossHistory

/-- The actual CrossHistory sets are unions with the just-detected violations.
Empirical supports are the images of the k sampled actions. Only preterminal
scans must pass the cap; the final scan need not pass. -/
theorem cross_prefix (A : Fin n → Fin n → ℝ) (δ : ℝ)
    (seed : BoardSets (Fin n) (Fin n))
    (selectPhase : ℕ → BoardSets (Fin n) (Fin n) → Phase (Fin n) (Fin n))
    (m b k P T : ℕ) (hp : P ≤ T)
    (X Y : ℕ → Fin k → Fin n)
    (sizes : seed.rows.card ≤ m ∧ seed.cols.card ≤ m)
    (preterminal : ∀ t, t+1<P → withinCap A δ b (phaseAt A δ seed selectPhase t)) :
    (requested (fun t => (ideal A δ seed selectPhase t).rows)
      (fun t => (ideal A δ seed selectPhase t).cols)
      (fun t => univ.image (X t)) (fun t => univ.image (Y t)) P).card ≤
      min (n^2) ((m+T*b)^2 + 2*n*k*T) := by
  apply cached_path _ _ _ _ m b k P T hp sizes
  · intro t _
    exact ⟨rows_mono A δ seed selectPhase (Nat.le_succ t),
      cols_mono A δ seed selectPhase (Nat.le_succ t)⟩
  · intro t ht
    constructor
    · apply le_trans (card_le_card ?_) (preterminal t ht).1
      intro i hi
      obtain ⟨hm,hn⟩ := mem_sdiff.mp hi
      simp only [ideal, extend, mem_union] at hm
      exact hm.resolve_left hn
    · apply le_trans (card_le_card ?_) (preterminal t ht).2
      intro i hi
      obtain ⟨hm,hn⟩ := mem_sdiff.mp hi
      simp only [ideal, extend, mem_union] at hm
      exact hm.resolve_left hn
  · intro t _
    exact ⟨by simpa using (card_image_le (s := (univ : Finset (Fin k))) (f := X t)),
      by simpa using (card_image_le (s := (univ : Finset (Fin k))) (f := Y t))⟩

#print axioms cross_prefix
end BinaryReduction.CrossCells
